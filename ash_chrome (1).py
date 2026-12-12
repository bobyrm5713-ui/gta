#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ПЕПЕЛ И ХРОМ — криминальный экшен с видом сверху (оригинальный город, герои и сюжет).

Вы — Ян «Гвоздь» Корн, только что вышедший из тюрьмы. Порт-Сегал живёт по своим законам, дядя Лёва ждёт должок,
а старый друг Боря ведёт себя слишком любезно. Угоняйте машины, уходите от полиции, собирайте долги, слушайте радио.

Управление:
  пешком:  WASD — ходьба, Shift — бег, мышь — прицел, ЛКМ — выстрел, E — сесть в машину
  в машине: W/S — газ и тормоз, A/D — руль, Пробел — ручник (дрифт), H — сигнал, Q/E — радиостанция, F — выйти
  Tab — карта, Esc — пауза, F11 — полный экран

Запуск:   python ash_chrome.py        (нужно: pip install pygame-ce)
Проверка: python ash_chrome.py --selftest
"""
from __future__ import annotations

import array
import heapq
import json
import math
import os
import random
import sys
import threading
import time
from pathlib import Path

os.environ.setdefault("PYGAME_HIDE_SUPPORT_PROMPT", "1")

TAU = math.pi * 2
RATE = 22050
W, H, FPS = 1280, 720, 60
TILE, MW, MH = 64, 68, 56


def clamp(v, lo, hi):
    return lo if v < lo else hi if v > hi else v


def lerp(a, b, t):
    return a + (b - a) * t


def mix(a, b, t):
    return tuple(int(lerp(x, y, t)) for x, y in zip(a, b))


def smooth(cur, target, speed, dt):
    return cur + (target - cur) * (1.0 - math.exp(-speed * dt))


def ease_out(t):
    t = clamp(t, 0.0, 1.0)
    return 1 - (1 - t) ** 3


def ease_back(t):
    t = clamp(t, 0.0, 1.0)
    return 1 + 2.70158 * (t - 1) ** 3 + 1.70158 * (t - 1) ** 2


def turn_toward(a, b, step):
    return a + clamp((b - a + math.pi) % TAU - math.pi, -step, step)


# ============================================================================
# 1. НАСТРОЙКИ И СОХРАНЕНИЕ
# ============================================================================
SETTINGS_PATH = Path.home() / ".ash_chrome.json"
DEFAULTS = {"brightness": 1.0, "music": 0.6, "sfx": 0.8, "duck": 0.5, "police": "normal", "minimap": True, "smooth": True,
            "voice": True, "night": True, "save": {"mission": 0, "money": 100, "inv": {"fists": [0, 0]}, "wcur": "fists", "armor": 0}}


def load_settings():
    s = json.loads(json.dumps(DEFAULTS))
    try:
        raw = json.loads(SETTINGS_PATH.read_text(encoding="utf-8"))
        s.update({k: v for k, v in raw.items() if k in DEFAULTS})
    except Exception:
        pass
    return s


def save_settings(s):
    try:
        SETTINGS_PATH.write_text(json.dumps(s, ensure_ascii=False, indent=1), encoding="utf-8")
    except OSError:
        pass


# ============================================================================
# 2. ГОРОД: процедурная карта с районами, дорогами и достопримечательностями
# ============================================================================
ROAD, SIDE, BLDG, GRASS, WATER, PLAZA, PARK = range(7)
ROOFS = [(124, 98, 90), (96, 110, 126), (142, 120, 94), (104, 124, 106), (130, 106, 120), (120, 120, 128), (152, 106, 88), (90, 102, 114), (136, 136, 122), (114, 88, 88)]


def is_road_x(x):
    return 3 <= x <= 64 and x % 12 in (3, 4)


def is_road_y(y):
    return 3 <= y <= 52 and y % 12 in (3, 4)


class World:
    def __init__(self, seed=7):
        rng = random.Random(seed)
        self.t = [[WATER] * MW for _ in range(MH)]
        self.roof = [[0] * MW for _ in range(MH)]
        self.bid = [[0] * MW for _ in range(MH)]
        self.trees, self.signs, self.pois, self.fountains = [], [], {}, []
        self.nb = 0
        for y in range(3, 53):
            for x in range(3, 65):
                self.t[y][x] = ROAD if (is_road_x(x) or is_road_y(y)) else SIDE
        self.nodes = {(i, j): ((4 + 12 * i) * TILE, (4 + 12 * j) * TILE) for i in range(6) for j in range(5)}
        spec = {(0, 0): "prison", (2, 1): "club", (1, 2): "garage", (3, 1): "police", (4, 3): "port", (0, 3): "hospital", (3, 2): "spray", (2, 2): "gunshop"}
        for bj in range(4):
            for bi in range(5):
                x0, y0 = 5 + 12 * bi, 5 + 12 * bj
                role = spec.get((bi, bj))
                getattr(self, "lot_" + role)(x0 + 1, y0 + 1) if role else self.lot_random(rng, x0 + 1, y0 + 1)
        self.pois["debt1"] = (22.5 * TILE, 5.5 * TILE)
        self.pois["debt2"] = (41.5 * TILE, 18 * TILE)
        self.pois["debt3"] = (29.5 * TILE, 46.5 * TILE)
        self.pois["boris"] = (self.pois["start"][0] - 1.0 * TILE, self.pois["start"][1] + 1.5 * TILE)

    def poi_tile(self, name):
        return int(self.pois[name][0] // TILE), int(self.pois[name][1] // TILE)

    def fill(self, x, y, w, h, kind):
        for yy in range(y, y + h):
            for xx in range(x, x + w):
                self.t[yy][xx] = kind

    def building(self, x, y, w, h, roof, sign=None):
        self.nb += 1
        for yy in range(y, y + h):
            for xx in range(x, x + w):
                self.t[yy][xx], self.roof[yy][xx], self.bid[yy][xx] = BLDG, roof, self.nb
        if sign:
            self.signs.append((x * TILE, y * TILE, w * TILE, h * TILE, sign[0], sign[1]))

    def lot_prison(self, x, y):
        self.fill(x, y, 8, 8, PLAZA)
        self.building(x, y, 5, 8, 5, ("ТЮРЬМА", (210, 210, 220)))
        self.pois["start"] = ((x + 6.5) * TILE, (y + 3) * TILE)

    def lot_club(self, x, y):
        self.fill(x, y, 8, 8, PLAZA)
        self.building(x, y, 8, 4, 4, ("НЕОН", (255, 90, 190)))
        self.pois["club"] = ((x + 4) * TILE, (y + 5.5) * TILE)

    def lot_garage(self, x, y):
        self.fill(x, y, 8, 8, PARK)
        self.building(x, y, 3, 2, 6, ("АВТОСЕРВИС", (255, 210, 120)))
        self.pois["garage"] = ((x + 5) * TILE, (y + 4.5) * TILE)

    def lot_police(self, x, y):
        self.fill(x, y, 8, 8, PARK)
        self.building(x, y, 8, 5, 1, ("ПОЛИЦИЯ №7", (120, 170, 255)))
        self.pois["police"] = ((x + 4) * TILE, (y + 6.5) * TILE)

    def lot_port(self, x, y):
        self.fill(x, y, 8, 8, PLAZA)
        self.building(x, y, 4, 8, 7, ("ПОРТ", (255, 200, 120)))
        self.building(x + 5, y, 3, 6, 8, None)
        self.pois["port"] = ((x + 6.5) * TILE, (y + 7) * TILE)
        self.pois["warehouse"] = ((x + 4.5) * TILE, (y + 3.5) * TILE)

    def lot_hospital(self, x, y):
        self.fill(x, y, 8, 8, PLAZA)
        self.building(x, y, 6, 5, 8, ("БОЛЬНИЦА", (255, 120, 120)))
        self.pois["hospital"] = ((x + 3) * TILE, (y + 6.5) * TILE)

    def lot_gunshop(self, x, y):
        self.fill(x, y, 8, 8, PLAZA)
        self.building(x, y, 4, 3, 3, ("ЕГЕРЬ", (150, 230, 160)))
        self.pois["gunshop"] = ((x + 2) * TILE, (y + 3.6) * TILE)

    def lot_spray(self, x, y):
        self.fill(x, y, 8, 8, PARK)
        self.building(x, y, 3, 2, 9, ("МОЙКА", (140, 220, 255)))
        self.pois["spray"] = ((x + 5) * TILE, (y + 4.5) * TILE)

    def lot_random(self, rng, x, y):
        r = rng.random()
        if r < 0.62:
            self.split(rng, x, y, 8, 8, 0)
        elif r < 0.78:
            self.fill(x, y, 8, 8, GRASS)
            for _ in range(rng.randint(6, 11)):
                self.trees.append((x + rng.random() * 8, y + rng.random() * 8))
            if rng.random() < 0.5:
                self.fountains.append(((x + 4) * TILE, (y + 4) * TILE))
        elif r < 0.9:
            self.fill(x, y, 8, 8, PLAZA)
        else:
            self.fill(x, y, 8, 8, PARK)

    def split(self, rng, x, y, w, h, depth):
        if depth >= 2 or (w <= 3 and h <= 3) or (depth and rng.random() < 0.25):
            self.building(x, y, w, h, rng.randrange(len(ROOFS)))
            return
        if w >= h and w >= 6:
            c = rng.randint(3, w - 3)
            self.split(rng, x, y, c, h, depth + 1)
            self.split(rng, x + c, y, w - c, h, depth + 1)
        elif h >= 6:
            c = rng.randint(3, h - 3)
            self.split(rng, x, y, w, c, depth + 1)
            self.split(rng, x, y + c, w, h - c, depth + 1)
        else:
            self.building(x, y, w, h, rng.randrange(len(ROOFS)))

    def tile(self, tx, ty):
        return self.t[ty][tx] if 0 <= tx < MW and 0 <= ty < MH else WATER

    def solid_px(self, x, y):
        return self.tile(int(x // TILE), int(y // TILE)) in (BLDG, WATER)

    def walkable_px(self, x, y):
        return self.tile(int(x // TILE), int(y // TILE)) in (SIDE, PLAZA, GRASS, PARK)


# ============================================================================
# 3. ГРАФИКА ГОРОДА: плитки, здания с тенями, деревья, миникарта
# ============================================================================
def font(size, bold=True):
    import pygame
    return pygame.font.SysFont("segoeui,arial,verdana,dejavusans", size, bold=bold)


class Gfx:
    CH = 8

    def __init__(self, world):
        import pygame
        self.pg = pygame
        self.w = world
        self.chunks = {}
        rnd = random.Random(3)
        self.road = [self.speckle((62, 64, 72), rnd, 90) for _ in range(4)]
        self.side = [self.speckle((156, 154, 148), rnd, 70, seam=(120, 118, 112)) for _ in range(4)]
        self.grass = [self.speckle((70, 126, 68), rnd, 160, blades=True) for _ in range(4)]
        self.plaza = [self.speckle((170, 150, 128), rnd, 60, seam=(136, 118, 100), checker=True) for _ in range(2)]
        self.park = [self.speckle((54, 56, 64), rnd, 80, bay=True) for _ in range(2)]
        self.water = [self.waves(rnd) for _ in range(4)]
        self.roofs = [[self.roof_tile(c, rnd) for _ in range(4)] for c in ROOFS]
        self.sh_n = pygame.Surface((TILE, 14), pygame.SRCALPHA)
        self.sh_n.fill((0, 0, 0, 80))
        self.sh_w = pygame.Surface((14, TILE), pygame.SRCALPHA)
        self.sh_w.fill((0, 0, 0, 80))
        f = font(22)
        self.labels = {}
        for x, y, w, h, text, col in world.signs:
            img = f.render(text, True, col)
            glow = pygame.Surface((img.get_width() + 16, img.get_height() + 10), pygame.SRCALPHA)
            for dx, dy in ((-3, 0), (3, 0), (0, -3), (0, 3)):
                glow.blit(f.render(text, True, mix(col, (0, 0, 0), 0.55)), (8 + dx, 5 + dy))
            glow.blit(img, (8, 5))
            self.labels[(x, y)] = glow
        self.mini = self.build_minimap()
        self.tree_cache = {}

    def speckle(self, base, rnd, n, seam=None, blades=False, checker=False, bay=False):
        pg = self.pg
        s = pg.Surface((TILE, TILE))
        s.fill(base)
        if checker:
            pg.draw.rect(s, mix(base, (255, 255, 255), 0.06), (0, 0, 32, 32))
            pg.draw.rect(s, mix(base, (255, 255, 255), 0.06), (32, 32, 32, 32))
        for _ in range(n):
            v = rnd.randint(-14, 14)
            c = tuple(int(clamp(b + v, 0, 255)) for b in base)
            if blades:
                x, y = rnd.randrange(TILE), rnd.randrange(TILE)
                pg.draw.line(s, (c[0], int(clamp(c[1] + 18, 0, 255)), c[2]), (x, y), (x + rnd.randint(-2, 2), y - rnd.randint(2, 4)))
            else:
                s.set_at((rnd.randrange(TILE), rnd.randrange(TILE)), c)
        if seam:
            pg.draw.line(s, seam, (0, 0), (TILE, 0))
            pg.draw.line(s, seam, (0, 0), (0, TILE))
            pg.draw.line(s, seam, (0, 32), (TILE, 32))
            pg.draw.line(s, seam, (32, 0), (32, TILE))
        if bay:
            pg.draw.line(s, (200, 200, 190), (TILE - 3, 6), (TILE - 3, TILE - 6), 2)
            pg.draw.line(s, (200, 200, 190), (3, 6), (3, TILE - 6), 2)
        return s

    def waves(self, rnd):
        pg = self.pg
        s = pg.Surface((TILE, TILE))
        s.fill((36, 84, 128))
        for _ in range(7):
            x, y = rnd.randrange(TILE - 18), rnd.randrange(TILE)
            pg.draw.line(s, (62, 118, 168), (x, y), (x + rnd.randint(8, 18), y), 2)
        return s

    def roof_tile(self, col, rnd):
        pg = self.pg
        s = pg.Surface((TILE, TILE))
        base = tuple(int(clamp(c + rnd.randint(-6, 6), 0, 255)) for c in col)
        s.fill(base)
        pg.draw.rect(s, mix(base, (0, 0, 0), 0.12), (0, 0, TILE, TILE), 2)
        for _ in range(rnd.randint(0, 2)):
            x, y = rnd.randrange(6, TILE - 26), rnd.randrange(6, TILE - 26)
            pg.draw.rect(s, mix(base, (255, 255, 255), 0.22), (x, y, 20, 16))
            pg.draw.rect(s, mix(base, (0, 0, 0), 0.35), (x, y, 20, 16), 2)
            pg.draw.circle(s, mix(base, (0, 0, 0), 0.4), (x + 10, y + 8), 5)
        return s

    def build_minimap(self):
        pg = self.pg
        k = 6
        m = pg.Surface((MW * k, MH * k))
        cols = {ROAD: (92, 94, 104), SIDE: (150, 148, 140), BLDG: (86, 90, 104), GRASS: (64, 112, 66), WATER: (30, 70, 108), PLAZA: (150, 138, 120), PARK: (82, 84, 92)}
        for y in range(MH):
            for x in range(MW):
                c = cols[self.w.t[y][x]]
                if self.w.t[y][x] == BLDG:
                    c = mix(ROOFS[self.w.roof[y][x]], (0, 0, 0), 0.45)
                pg.draw.rect(m, c, (x * k, y * k, k, k))
        return m

    def chunk(self, cx, cy):
        key = (cx, cy)
        if key in self.chunks:
            return self.chunks[key]
        pg, w, CHs = self.pg, self.w, self.CH
        S = CHs * TILE
        surf = pg.Surface((S, S))
        for ty in range(cy * CHs, cy * CHs + CHs):
            for tx in range(cx * CHs, cx * CHs + CHs):
                px, py = (tx - cx * CHs) * TILE, (ty - cy * CHs) * TILE
                t = w.tile(tx, ty)
                h = (tx * 7 + ty * 13) % 4
                if t == ROAD:
                    surf.blit(self.road[h], (px, py))
                    self.road_marks(surf, tx, ty, px, py)
                elif t == SIDE:
                    surf.blit(self.side[h], (px, py))
                elif t == GRASS:
                    surf.blit(self.grass[h], (px, py))
                elif t == PLAZA:
                    surf.blit(self.plaza[h % 2], (px, py))
                elif t == PARK:
                    surf.blit(self.park[h % 2], (px, py))
                elif t == WATER:
                    surf.blit(self.water[h], (px, py))
                    if any(w.tile(tx + dx, ty + dy) != WATER for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))):
                        pg.draw.rect(surf, (200, 214, 222), (px, py, TILE, TILE), 1)
                else:
                    bid = w.bid[ty][tx]
                    surf.blit(self.roofs[w.roof[ty][tx]][h], (px, py))
                    for dx, dy, line in ((0, -1, ((0, 0), (TILE, 0))), (-1, 0, ((0, 0), (0, TILE))), (0, 1, ((0, TILE - 1), (TILE, TILE - 1))), (1, 0, ((TILE - 1, 0), (TILE - 1, TILE)))):
                        if w.bid[clamp(ty + dy, 0, MH - 1)][clamp(tx + dx, 0, MW - 1)] != bid:
                            light = dx < 0 or dy < 0
                            pg.draw.line(surf, (235, 232, 224) if light else (30, 30, 36), (px + line[0][0], py + line[0][1]), (px + line[1][0], py + line[1][1]), 4 if not light else 2)
                if t != BLDG:
                    if w.tile(tx, ty - 1) == BLDG:
                        surf.blit(self.sh_n, (px, py))
                    if w.tile(tx - 1, ty) == BLDG:
                        surf.blit(self.sh_w, (px, py))
        x0, y0 = cx * S, cy * S
        for x, y, ww, hh, text, col in w.signs:
            img = self.labels[(x, y)]
            if x < x0 + S and x + ww > x0 and y < y0 + S and y + hh > y0:
                surf.blit(img, (x + ww / 2 - img.get_width() / 2 - x0, y + hh / 2 - img.get_height() / 2 - y0))
        for fx, fy in w.fountains:
            if x0 - 80 < fx < x0 + S + 80 and y0 - 80 < fy < y0 + S + 80:
                pg.draw.circle(surf, (170, 170, 176), (fx - x0, fy - y0), 52)
                pg.draw.circle(surf, (70, 140, 190), (fx - x0, fy - y0), 44)
                pg.draw.circle(surf, (150, 210, 240), (fx - x0, fy - y0), 14)
        for tx_, ty_ in w.trees:
            px_, py_ = tx_ * TILE, ty_ * TILE
            if x0 - 50 < px_ < x0 + S + 50 and y0 - 50 < py_ < y0 + S + 50:
                self.draw_tree(surf, px_ - x0, py_ - y0, int(tx_ * 31 + ty_ * 17))
        self.chunks[key] = surf
        return surf

    def draw_tree(self, surf, x, y, seed):
        pg = self.pg
        r = 22 + seed % 9
        pg.draw.circle(surf, (24, 52, 28), (x + 8, y + 10), r)
        pg.draw.circle(surf, (40, 92, 44), (x, y), r)
        pg.draw.circle(surf, (58, 120, 58), (x - 5, y - 6), int(r * 0.7))
        pg.draw.circle(surf, (96, 160, 84), (x - 9, y - 10), int(r * 0.3))

    def road_marks(self, surf, tx, ty, px, py):
        pg = self.pg
        ry, rx = is_road_y(ty), is_road_x(tx)
        yellow, white = (214, 186, 70), (224, 224, 218)
        if rx and not ry:
            if tx % 12 == 3:
                for a in (8, 40):
                    pg.draw.line(surf, yellow, (px + TILE - 2, py + a), (px + TILE - 2, py + a + 20), 3)
            else:
                for a in (8, 40):
                    pg.draw.line(surf, yellow, (px + 1, py + a), (px + 1, py + a + 20), 3)
            if ty % 12 in (2, 5):
                for k in range(6, TILE - 4, 12):
                    pg.draw.rect(surf, white, (px + k, py + 6, 7, TILE - 12))
            for dx in (-1, 1):
                if self.w.tile(tx + dx, ty) != ROAD:
                    pg.draw.line(surf, (190, 188, 180) if self.w.tile(tx + dx, ty) != WATER else (120, 120, 126), (px + (TILE - 2 if dx > 0 else 1), py), (px + (TILE - 2 if dx > 0 else 1), py + TILE), 3)
        elif ry and not rx:
            if ty % 12 == 3:
                for a in (8, 40):
                    pg.draw.line(surf, yellow, (px + a, py + TILE - 2), (px + a + 20, py + TILE - 2), 3)
            else:
                for a in (8, 40):
                    pg.draw.line(surf, yellow, (px + a, py + 1), (px + a + 20, py + 1), 3)
            if tx % 12 in (2, 5):
                for k in range(6, TILE - 4, 12):
                    pg.draw.rect(surf, white, (px + 6, py + k, TILE - 12, 7))
            for dy in (-1, 1):
                if self.w.tile(tx, ty + dy) != ROAD:
                    pg.draw.line(surf, (190, 188, 180) if self.w.tile(tx, ty + dy) != WATER else (120, 120, 126), (px, py + (TILE - 2 if dy > 0 else 1)), (px + TILE, py + (TILE - 2 if dy > 0 else 1)), 3)
        else:
            pass


# ============================================================================
# 4. ЗВУК: радиостанции и эффекты синтезируются кодом
# ============================================================================
def _midi(m):
    return 440.0 * 2 ** ((m - 69) / 12.0)


def _render(dur, fn, gain=1.0):
    n = int(RATE * dur)
    out = array.array("h", [0]) * n
    for i in range(n):
        out[i] = int(clamp(fn(i / RATE) * gain, -1.0, 1.0) * 30000)
    return out


STATIONS = ["Неон FM", "Лаунж 89", "Пыль и гитары"]


def synth_station(idx):
    random.seed(40 + idx)
    bpm, bars = (108, 8) if idx == 0 else (84, 8) if idx == 1 else (126, 8)
    beat = 60.0 / bpm
    n = int(bars * 4 * beat * RATE)
    buf = [0.0] * n

    def tone(start, dur, freq, vol, decay, harm):
        s0 = int(start * RATE)
        ln = min(int(dur * RATE), n - s0)
        if ln <= 0:
            return
        k = math.exp(-decay / RATE)
        att = int(0.006 * RATE)
        for h, a in harm:
            w = TAU * freq * h / RATE
            amp, e, ph = vol * a, 1.0, 0.0
            for i in range(ln):
                buf[s0 + i] += amp * e * (i / att if i < att else 1.0) * math.sin(ph)
                ph += w
                e *= k

    def noise(start, dur, vol, decay, hp=False):
        s0 = int(start * RATE)
        prev = 0.0
        for i in range(min(int(dur * RATE), n - s0)):
            r = random.uniform(-1, 1)
            buf[s0 + i] += ((r - prev) if hp else r) * vol * math.exp(-decay * i / RATE)
            prev = r

    def kick(start, vol=0.5):
        s0 = int(start * RATE)
        for i in range(min(int(0.2 * RATE), n - s0)):
            t = i / RATE
            buf[s0 + i] += math.sin(TAU * (50 + 90 * math.exp(-t * 28)) * t) * math.exp(-t * 15) * vol
    if idx == 0:
        prog = [(57, [0, 3, 7]), (53, [0, 4, 7]), (48, [0, 4, 7]), (55, [0, 4, 7])] * 2
        for bar, (root, ch) in enumerate(prog):
            t0 = bar * 4 * beat
            for b in range(4):
                kick(t0 + b * beat)
                noise(t0 + b * beat + beat / 2, 0.05, 0.08, 60, True)
            for k in range(8):
                tone(t0 + k * beat / 2, beat * 0.42, _midi(root - 24), 0.2, 7.0, ((1, 1.0), (2, 0.4), (3, 0.2)))
            for k in range(16):
                tone(t0 + k * beat / 4, beat * 0.5, _midi(root + 12 + ch[(0, 1, 2, 1, 2, 1, 0, 2)[k % 8]] + (12 if k % 8 == 7 else 0)), 0.07, 9.0, ((1, 1.0), (2, 0.5), (3, 0.25)))
            for c in ch:
                tone(t0, 4 * beat, _midi(root + c), 0.04, 0.35, ((1, 1.0), (2, 0.3)))
        for rep in (0, 1):
            for b, note, d in ((0, 76, 1.5), (1.5, 74, 0.5), (2, 72, 2), (4, 69, 1.5), (5.5, 72, 0.5), (6, 76, 2), (8, 77, 1.5), (9.5, 76, 0.5), (10, 72, 2), (12, 74, 1.5), (13.5, 71, 0.5), (14, 67, 2)):
                tone((16 * rep + b) * beat, d * beat * 0.95, _midi(note), 0.09, 3.0, ((1, 1.0), (2, 0.2), (3, 0.1)))
    elif idx == 1:
        prog = [(50, [0, 3, 7, 10, 14]), (43, [0, 4, 7, 10, 14]), (48, [0, 4, 7, 11, 14]), (45, [0, 4, 7, 10, 13])] * 2
        for bar, (root, ch) in enumerate(prog):
            t0 = bar * 4 * beat
            for b in range(4):
                tone(t0 + b * beat, beat * 0.9, _midi(root - 12 + (0, 7, 4, 7)[b] * (1 if b else 0)), 0.2, 3.0, ((1, 1.0), (2, 0.3)))
                if b in (1, 3):
                    noise(t0 + b * beat, 0.12, 0.05, 25)
            for k, off in ((0.5, 1), (2.5, 2), (3.5, 3)):
                for c in ch[:4]:
                    tone(t0 + k * beat, beat * 1.2, _midi(root + 12 + c), 0.045, 3.4, ((1, 1.0), (2, 0.5), (4, 0.15)))
            tone(t0 + 1.5 * beat, beat * 1.5, _midi(root + 31 + (bar % 3) * 2), 0.07, 2.2, ((1, 1.0), (3, 0.2)))
    else:
        prog = [(40, 0), (40, 0), (43, 3), (45, 5), (40, 0), (40, 0), (47, 7), (45, 5)]
        for bar, (root, off) in enumerate(prog):
            t0 = bar * 4 * beat
            for k in range(8):
                for iv in (0, 7, 12):
                    tone(t0 + k * beat / 2, beat * 0.45, _midi(root + iv), 0.07, 8.0, ((1, 1.0), (3, 0.33), (5, 0.2), (7, 0.1)))
            for b in range(4):
                if b in (0, 2):
                    kick(t0 + b * beat, 0.55)
                else:
                    noise(t0 + b * beat, 0.14, 0.2, 22)
                noise(t0 + b * beat + beat / 2, 0.04, 0.06, 70, True)
            if bar % 2:
                for k, note in enumerate((64, 67, 69, 67, 64, 62)):
                    tone(t0 + k * beat * 0.66, beat * 0.6, _midi(note + 12), 0.08, 4.0, ((1, 1.0), (2, 0.3), (3, 0.3), (5, 0.1)))
    peak = max(max(buf), -min(buf), 1e-6)
    fin = int(0.04 * RATE)
    out = array.array("h", [0]) * n
    for i in range(n):
        g = i / fin if i < fin else (n - i) / fin if i > n - fin else 1.0
        out[i] = int(buf[i] / peak * 24000 * g)
    return out


def make_sfx():
    s = {}
    for k, f in enumerate((36, 52, 74, 104, 140)):
        s[f"eng{k}"] = _render(0.5, lambda t, f=f: (math.sin(TAU * f * t) + 0.5 * math.sin(TAU * f * 2 * t) + 0.3 * math.sin(TAU * f * 3 * t) + 0.12 * math.sin(TAU * f * 5 * t)) * (0.8 + 0.2 * math.sin(TAU * f * 0.5 * t)), 0.22)
    s["horn"] = _render(0.4, lambda t: (math.sin(TAU * 420 * t) + math.sin(TAU * 530 * t)) * min(1.0, t / 0.02) * min(1.0, (0.4 - t) / 0.04), 0.35)
    s["crash"] = _render(0.45, lambda t: (random.uniform(-1, 1) * math.exp(-t * 14) + math.sin(TAU * (90 - 50 * t) * t) * math.exp(-t * 9)), 0.8)
    def gun(f0, dn, dt_, dur, gain):
        return _render(dur, lambda t: random.uniform(-1, 1) * math.exp(-t * dn) + math.sin(TAU * (f0 - 70 * t) * t) * math.exp(-t * dt_), gain)
    s["shot_pistol"], s["shot_revolver"] = gun(160, 40, 24, 0.2, 0.7), gun(110, 26, 14, 0.38, 0.85)
    s["shot_smg"], s["shot_shotgun"], s["shot_rifle"] = gun(210, 60, 38, 0.12, 0.6), gun(80, 18, 10, 0.5, 0.9), gun(140, 44, 26, 0.2, 0.75)
    s["shot"] = s["shot_pistol"]
    s["reload"] = _render(0.4, lambda t: (math.sin(TAU * 700 * t) * math.exp(-t * 90) + (math.sin(TAU * 480 * (t - 0.22)) * math.exp(-(t - 0.22) * 70) if t > 0.22 else 0)) + random.uniform(-1, 1) * 0.15 * math.exp(-t * 60), 0.55)
    s["empty"] = _render(0.07, lambda t: math.sin(TAU * 1600 * t) * math.exp(-t * 100), 0.4)
    s["boom"] = _render(1.0, lambda t: (random.uniform(-1, 1) * math.exp(-t * 6) + math.sin(TAU * (70 - 40 * t) * t) * math.exp(-t * 4)) * min(1.0, t / 0.005), 0.9)
    s["swing"] = _render(0.22, lambda t: random.uniform(-1, 1) * math.sin(math.pi * t / 0.22) ** 2, 0.25)
    s["buy"] = _render(0.45, lambda t: (math.sin(TAU * 988 * t) + math.sin(TAU * 1319 * t) * (1 if t > 0.1 else 0)) * math.exp(-t * 8), 0.4)
    lp = [0.0]

    def rn(t):
        lp[0] += (random.uniform(-1, 1) - lp[0]) * 0.35
        return lp[0]
    s["rain"] = _render(1.2, rn, 0.5)
    s["siren"] = _render(1.2, lambda t: math.sin(TAU * (800 + 260 * math.sin(TAU * t / 1.2)) * t) * 0.8, 0.18)
    s["tire"] = _render(0.4, lambda t: random.uniform(-1, 1) * 0.5 + math.sin(TAU * 1400 * t) * 0.2, 0.18)
    s["cash"] = _render(0.5, lambda t: (math.sin(TAU * 1320 * t) + math.sin(TAU * 1760 * t) * (1 if t > 0.08 else 0)) * math.exp(-t * 7), 0.4)
    s["bad"] = _render(0.9, lambda t: math.sin(TAU * (300 - 160 * t) * t) * math.exp(-t * 2.4), 0.5)
    s["click"] = _render(0.045, lambda t: math.sin(TAU * 1000 * t) * math.exp(-t * 130), 0.5)
    s["hover"] = _render(0.03, lambda t: math.sin(TAU * 760 * t) * math.exp(-t * 200), 0.2)
    s["door"] = _render(0.18, lambda t: math.sin(TAU * 110 * t) * math.exp(-t * 28) + random.uniform(-1, 1) * 0.3 * math.exp(-t * 60), 0.6)
    s["punch"] = _render(0.12, lambda t: math.sin(TAU * 130 * t) * math.exp(-t * 36) + random.uniform(-1, 1) * 0.4 * math.exp(-t * 80), 0.6)
    return s


class Audio:
    def __init__(self, settings):
        self.s = settings
        self.ok, self.snd, self.last = False, {}, {}
        self.stations = [None, None, None]
        self.cur, self.mode, self.gain, self.started_ch = 0, "menu", 0.0, None
        self.eng_bucket, self.eng_ch, self.sir_ch, self.tire_ch = -1, None, None, None
        try:
            import pygame
            if not pygame.mixer.get_init():
                pygame.mixer.init(RATE, -16, 1, 512)
            self.pg = pygame
            self.ok = pygame.mixer.get_init() is not None
        except Exception:
            self.ok = False
        if self.ok:
            self.pg.mixer.set_num_channels(16)
            self.eng_ch, self.sir_ch, self.tire_ch, self.mus_ch, self.rain_ch = (self.pg.mixer.Channel(i) for i in (10, 11, 12, 13, 14))
            threading.Thread(target=self._build, daemon=True).start()

    def _build(self):
        raw = make_sfx()
        self.raw_sfx = raw
        for i in range(3):
            self.stations_raw = getattr(self, "stations_raw", [None, None, None])
            self.stations_raw[i] = synth_station(i)

    def ready(self):
        if not self.ok or not hasattr(self, "raw_sfx") or self.snd:
            return
        for k, v in self.raw_sfx.items():
            self.snd[k] = self.pg.mixer.Sound(buffer=v.tobytes())

    def play(self, name, vol=1.0, cd=0.0):
        if not self.ok or name not in self.snd:
            return
        now = time.time()
        if now - self.last.get(name, 0) < cd:
            return
        self.last[name] = now
        self.snd[name].set_volume(clamp(self.s["sfx"] * vol, 0, 1))
        self.snd[name].play()

    def set_mode(self, mode):
        self.mode = mode

    def next_station(self, d):
        self.cur = (self.cur + d) % len(STATIONS)
        self.playing = None

    def update(self, dt, speed01=0.0, driving=False, siren=False, drift=0.0, voice=False, rain=0.0):
        if not self.ok:
            return
        self.ready()
        if not self.snd:
            return
        sr = getattr(self, "stations_raw", [None, None, None])
        want = 0 if self.mode == "menu" else self.cur
        if self.mode != "menu" and not driving and self.cur < 0:
            want = 0
        snd = getattr(self, "_st_snd", {})
        if sr[want] is not None and want not in snd:
            snd[want] = self.pg.mixer.Sound(buffer=sr[want].tobytes())
            self._st_snd = snd
        if want in snd and getattr(self, "playing", None) != want:
            self.mus_ch.play(snd[want], loops=-1, fade_ms=600)
            self.playing = want
        target = 1.0 if self.mode == "menu" else (self.s["duck"] if driving else self.s["duck"] * 0.35)
        if voice:
            target *= 0.3
        self.gain += (target - self.gain) * (1 - math.exp(-dt * 1.6))
        self.mus_ch.set_volume(clamp(self.s["music"] * self.gain, 0, 1))
        if rain > 0.05:
            if not self.rain_ch.get_busy():
                self.rain_ch.play(self.snd["rain"], loops=-1)
            self.rain_ch.set_volume(clamp(self.s["sfx"] * 0.28 * rain, 0, 1))
        elif self.rain_ch.get_busy():
            self.rain_ch.stop()
        # двигатель
        if driving:
            b = min(4, int(speed01 * 5))
            if b != self.eng_bucket:
                self.eng_ch.play(self.snd[f"eng{b}"], loops=-1)
                self.eng_bucket = b
            self.eng_ch.set_volume(clamp(self.s["sfx"] * (0.25 + 0.5 * speed01), 0, 1))
        elif self.eng_bucket >= 0:
            self.eng_ch.stop()
            self.eng_bucket = -1
        if siren and not self.sir_ch.get_busy():
            self.sir_ch.play(self.snd["siren"], loops=-1)
        elif not siren and self.sir_ch.get_busy():
            self.sir_ch.stop()
        self.sir_ch.set_volume(clamp(self.s["sfx"] * 0.5, 0, 1))
        if drift > 0.3 and not self.tire_ch.get_busy():
            self.tire_ch.play(self.snd["tire"], loops=-1)
        elif drift <= 0.3 and self.tire_ch.get_busy():
            self.tire_ch.stop()
        self.tire_ch.set_volume(clamp(self.s["sfx"] * 0.4 * min(1.0, drift), 0, 1))


# ============================================================================
# 5. СУЩНОСТИ: машины, люди, физика, ИИ
# ============================================================================
KINDS = {"sedan": dict(L=58, Wd=30, acc=300, vmax=360, steer=2.5, hp=100, mass=1.0, name="Седан"),
         "taxi": dict(L=58, Wd=30, acc=320, vmax=380, steer=2.6, hp=100, mass=1.0, name="Такси"),
         "sport": dict(L=56, Wd=29, acc=430, vmax=520, steer=2.9, hp=90, mass=0.9, name="Купе"),
         "van": dict(L=70, Wd=34, acc=230, vmax=290, steer=2.0, hp=150, mass=1.5, name="Фургон"),
         "police": dict(L=58, Wd=30, acc=380, vmax=470, steer=2.8, hp=140, mass=1.1, name="Полицейская")}
CAR_COLORS = [(190, 50, 50), (50, 90, 170), (230, 190, 60), (225, 225, 220), (30, 30, 36), (60, 140, 90), (130, 134, 140), (230, 120, 40), (140, 60, 160)]


class Car:
    def __init__(self, kind, x, y, ang, color):
        self.kind, self.x, self.y, self.ang, self.color = kind, x, y, ang, color
        sp = KINDS[kind]
        self.sp = sp
        self.vx = self.vy = 0.0
        self.hp, self.driver = float(sp["hp"]), None
        self.thr = self.steer = 0.0
        self.hand = False
        self.stuck, self.rev = 0.0, 0.0
        self.path, self.prev, self.dest = [], None, None
        self.cruise = random.uniform(130, 180)
        self.burn, self.dead, self.drift = 0.0, False, 0.0
        self.id = random.random()

    def speed(self):
        return math.hypot(self.vx, self.vy)

    def points(self, x, y, ang):
        c, s = math.cos(ang), math.sin(ang)
        hl, hw = self.sp["L"] / 2 - 2, self.sp["Wd"] / 2 - 1
        out = []
        for a in (-hl, 0, hl):
            for b in (-hw, hw):
                out.append((x + c * a - s * b, y + s * a + c * b))
        out += [(x + c * hl, y + s * hl), (x - c * hl, y - s * hl)]
        return out

    def collides(self, world, x, y, ang):
        return any(world.solid_px(px, py) for px, py in self.points(x, y, ang))

    def circles(self):
        c, s = math.cos(self.ang), math.sin(self.ang)
        d = self.sp["L"] * 0.26
        r = self.sp["Wd"] * 0.58
        return [(self.x + c * d, self.y + s * d, r), (self.x - c * d, self.y - s * d, r)]

    def step(self, dt, world):
        """Физика: ускорение, сцепление (дрифт при ручнике), столкновения со стенами. Возвращает силу удара."""
        sp = self.sp
        c, s = math.cos(self.ang), math.sin(self.ang)
        vf = self.vx * c + self.vy * s
        vl = -self.vx * s + self.vy * c
        thr = self.thr if self.hp > 0 else 0.0
        if thr > 0:
            vf += sp["acc"] * thr * dt * (1 - max(0.0, vf) / (sp["vmax"] * 1.05))
        elif thr < 0:
            vf += sp["acc"] * (1.5 if vf > 8 else 0.55) * thr * dt
            vf = max(vf, -sp["vmax"] * 0.38)
        vf *= math.exp(-(0.35 if thr else 0.9) * dt)
        if self.hand:
            vf *= math.exp(-0.9 * dt)
        grip = (1.5 if self.hand else 7.5) * (1.0 - 0.3 * getattr(self, "wet", 0.0))
        self.drift = min(1.5, abs(vl) / 140.0)
        vl *= math.exp(-grip * dt)
        turn = self.steer * sp["steer"] * clamp(vf / 110.0, -1, 1) / (1 + abs(vf) / 650.0)
        if self.hand:
            turn *= 1.45
        nang = self.ang + turn * dt
        if not self.collides(world, self.x, self.y, nang):
            self.ang = nang
        else:
            vf *= 0.92
        c, s = math.cos(self.ang), math.sin(self.ang)
        self.vx, self.vy = c * vf - s * vl, s * vf + c * vl
        sp0 = math.hypot(self.vx, self.vy)
        nx, ny = self.x + self.vx * dt, self.y + self.vy * dt
        hit = 0.0
        if not self.collides(world, nx, ny, self.ang):
            self.x, self.y = nx, ny
        elif not self.collides(world, nx, self.y, self.ang):
            self.x = nx
            hit, self.vy = sp0, self.vy * -0.25
        elif not self.collides(world, self.x, ny, self.ang):
            self.y = ny
            hit, self.vx = sp0, self.vx * -0.25
        else:
            hit, self.vx, self.vy = sp0, self.vx * -0.3, self.vy * -0.3
        return hit


class Ped:
    def __init__(self, x, y, kind="civ"):
        self.x, self.y, self.kind = x, y, kind
        self.ang = random.random() * TAU
        self.vx = self.vy = 0.0
        self.hp = 40.0 if kind == "civ" else 70.0
        self.state, self.timer = "walk", random.uniform(1, 4)
        self.walk = random.random() * 10
        self.color = random.choice([(180, 70, 70), (70, 110, 180), (200, 180, 80), (90, 150, 100), (160, 90, 170), (210, 210, 210), (60, 60, 70)])
        self.hair = random.choice([(40, 30, 24), (120, 80, 40), (210, 190, 110), (30, 30, 30), (150, 60, 40)])
        self.cd, self.alert, self.id = random.uniform(0.5, 1.5), 0.0, random.random()
        self.weapon, self.flash = None, 0.0
        self.down = 0.0

    def move(self, world, vx, vy, dt, r=7):
        nx, ny = self.x + vx * dt, self.y + vy * dt
        if not world.solid_px(nx + (r if vx > 0 else -r), self.y):
            self.x = nx
        if not world.solid_px(self.x, ny + (r if vy > 0 else -r)):
            self.y = ny


class Player:
    def __init__(self, x, y):
        self.x, self.y, self.ang = x, y, 0.0
        self.vx = self.vy = 0.0
        self.hp, self.car, self.walk = 100.0, None, 0.0
        self.inv, self.wcur, self.armor = {"fists": [0, 0]}, "fists", 0.0
        self.cd = self_cd = 0.0
        self.reload_t, self.bloom, self.swing, self.flash = None, 0.0, 0.0, 0.0


# ============================================================================
# 6. ОРУЖИЕ
# ============================================================================
WEAPON_ORDER = ["fists", "bat", "pistol", "revolver", "smg", "shotgun", "rifle", "grenade"]
WEAPONS = {
    "fists": dict(name="Кулаки", kind="melee", dmg=18, cd=0.42, rng=44, price=0, desc="Всегда с вами"),
    "bat": dict(name="Бейсбольная бита", kind="melee", dmg=44, cd=0.62, rng=62, price=120, desc="Тяжёлый удар по ближнему"),
    "pistol": dict(name="Пистолет «Шершень»", kind="gun", dmg=26, cd=0.26, mag=12, spread=0.022, speed=1050, pellets=1, auto=False, life=0.8, price=0, ammo_pack=12, ammo_price=15, snd="shot_pistol",
                   rel=1.35, flash=6, bloom=0.012, desc="Лёгкий и точный"),
    "revolver": dict(name="Револьвер «Бульдог»", kind="gun", dmg=62, cd=0.64, mag=6, spread=0.014, speed=1150, pellets=1, auto=False, life=0.9, price=450, ammo_pack=6, ammo_price=22,
                     snd="shot_revolver", rel=2.1, flash=8, bloom=0.03, desc="Редкие, но тяжёлые выстрелы"),
    "smg": dict(name="Пистолет-пулемёт «Шмель»", kind="gun", dmg=13, cd=0.072, mag=32, spread=0.04, speed=1000, pellets=1, auto=True, life=0.7, price=900, ammo_pack=32, ammo_price=32,
                snd="shot_smg", rel=1.9, flash=6, bloom=0.006, desc="Много пуль, большой разброс"),
    "shotgun": dict(name="Дробовик «Кабан»", kind="gun", dmg=11, cd=0.88, mag=6, spread=0.2, speed=950, pellets=8, auto=False, life=0.32, price=1100, ammo_pack=6, ammo_price=20,
                    snd="shot_shotgun", rel=2.5, flash=11, bloom=0.03, desc="Страшен вблизи"),
    "rifle": dict(name="Автомат «Лавина»", kind="gun", dmg=21, cd=0.098, mag=30, spread=0.026, speed=1250, pellets=1, auto=True, life=1.0, price=1800, ammo_pack=30, ammo_price=36,
                  snd="shot_rifle", rel=2.2, flash=8, bloom=0.005, desc="Точный и дальнобойный"),
    "grenade": dict(name="Граната", kind="throw", dmg=130, cd=0.9, price=250, ammo_pack=1, ammo_price=250, desc="Бросок и взрыв через 1,5 с"),
}
SHOP_ITEMS = [("armor", "Бронежилет", 300, "Гасит часть урона"), ("medkit", "Аптечка", 80, "+60 здоровья")] + [(k, WEAPONS[k]["name"], WEAPONS[k]["price"], WEAPONS[k]["desc"]) for k in WEAPON_ORDER[1:]]

# ============================================================================
# 7. СЮЖЕТ: герои, миссии как последовательность шагов
# ============================================================================
NARR, ART, LEV, BORIS, RITA = "Рассказчик", "Артём", "Лев Маркович", "Борис", "Маргарита"
SPEAKER_COLORS = {NARR: (190, 200, 210), ART: (120, 230, 240), LEV: (250, 210, 110), BORIS: (255, 170, 90), RITA: (255, 110, 200)}
INTRO = [(NARR, "Северная Гавань. Октябрь 1992-го. Дождь смывает афиши и чужие следы."),
         (NARR, "Артём Ковалёв, по прозвищу Гвоздь, девять лет считал дни за решёткой. Сегодня ворота наконец открылись."),
         (ART, "Свобода пахнет мокрым асфальтом. Ни денег, ни машины, ни плана. Ладно, разберёмся.")]
MISSIONS = [
    dict(title="Выход", reward=150, steps=[
        dict(t="goto", poi="boris", text="Подойти к Борису, он ждёт у ворот", r=80),
        dict(t="dialog", lines=[(BORIS, "Артём! Девять лет, а ты всё такой же худой. Лев Маркович велел тебя встретить."), (BORIS, "Держи, пригодится. Пистолет и пара обойм. Он ждёт тебя, но сначала нужна машина."),
                                (BORIS, "Угони любую и пригони к автосервису Рыжова. Там тебя встретят."), (ART, "Угнать машину в первый же день на свободе. Отличное начало.")], give="pistol"),
        dict(t="getcar", text="Сесть в любую машину (E рядом с ней)"),
        dict(t="goto", poi="garage", text="Отогнать машину к автосервису Рыжова", r=120, car=True),
        dict(t="dialog", lines=[(LEV, "Артём? Это Лев Маркович. Слышал, ты уже за рулём. Хватка осталась."), (LEV, "Есть три должника. Объедешь, соберёшь, привезёшь мне в клуб «Неон». Адреса на карте.")])]),
    dict(title="Долги", reward=400, steps=[
        dict(t="collect", pois=["debt1", "debt2", "debt3"], text="Объехать должников", r=95, heat_at=2,
             lines=[[(NARR, "Первый должник, хозяин шиномонтажки. Отдаёт молча, глаза в пол.")], [(NARR, "Второй, владелец кафе. Платит и просит больше не приезжать.")],
                    [(NARR, "Третий. Кто-то уже вызвал полицию. Вдали слышны сирены!")]]),
        dict(t="escape", text="Оторваться от полиции (звёзды должны пропасть)"),
        dict(t="goto", poi="club", text="Отвезти деньги Льву Марковичу в клуб «Неон»", r=110, car=True),
        dict(t="dialog", lines=[(LEV, "Всё сошлось до копейки. Давно такого не видел."), (LEV, "Но есть проблема. Борис стал слишком богатым для своей зарплаты."), (LEV, "Проследи за ним, Артём. Если он встретится не с теми людьми, я хочу знать.")])]),
    dict(title="Хвост", reward=600, steps=[
        dict(t="follow", poi_from="club", poi_to="port", text="Следовать за Борисом, не приближаясь и не теряя его из виду"),
        dict(t="dialog", lines=[(NARR, "Борис паркуется у складов порта. Из тени выходят люди в тёмных плащах."), (RITA, "Ты привёл его? Лев Маркович ничего не подозревает?"),
                                (BORIS, "Он верит каждому слову. Через неделю клуб будет вашим."), (ART, "Значит, Борис. И Маргарита Вольская за ним. Льву Марковичу это не понравится.")])]),
    dict(title="Склад", reward=1200, steps=[
        dict(t="dialog", lines=[(LEV, "Артём, Борис продал меня Вольской. Её товар лежит на складе в порту. Заберёшь — мы её разорим."), (LEV, "Охрана вооружена. Заедь в магазин «Егерь» и купи что-нибудь серьёзнее пистолета."),
                                (ART, "Вооружиться в охотничьем магазине. Звучит почти законно.")]),
        dict(t="goto", poi="gunshop", text="Заехать в магазин «Егерь» (E у витрины откроет магазин)", r=130),
        dict(t="goto", poi="warehouse", text="Добраться до склада в порту", r=330, car=False),
        dict(t="kill", poi="warehouse", count=6, text="Расправиться с охраной склада"),
        dict(t="goto", poi="warehouse", text="Забрать груз из склада", r=70, heat_at=1),
        dict(t="dialog", lines=[(ART, "Ящики с оружием и деньгами. Лев Маркович будет доволен."), (NARR, "Из города уже слышны сирены. Времени мало.")], alert=4.0),
        dict(t="escape", text="Оторваться от полиции"),
        dict(t="goto", poi="club", text="Вернуться в клуб «Неон»", r=110, car=True),
        dict(t="dialog", lines=[(LEV, "Молодец. Вольская получила по заслугам. А вот Борис пока ушёл."), (NARR, "Продолжение следует: ночной мост, погоня и последний разговор.")])]),
]

# ============================================================================
# 8. ОЗВУЧКА: нейроголоса edge-tts (нужен интернет) или голоса системы; реплики кэшируются
# ============================================================================
VOICE_PARAMS = {NARR: ("ru-RU-SvetlanaNeural", "-6%", "-10Hz"), ART: ("ru-RU-DmitryNeural", "+0%", "-6Hz"), LEV: ("ru-RU-DmitryNeural", "-14%", "-30Hz"),
                BORIS: ("ru-RU-DmitryNeural", "+9%", "+14Hz"), RITA: ("ru-RU-SvetlanaNeural", "+5%", "+8Hz"), "Полиция": ("ru-RU-DmitryNeural", "+12%", "-2Hz")}
BARKS = ["Полиция! Остановите машину!", "Всем постам, подозреваемый уходит на север!", "Бросай оружие, руки вверх!", "Он вооружён, будьте осторожны!"]


class Voice:
    def __init__(self, settings):
        import hashlib
        import queue
        self.hashlib, self.s = hashlib, settings
        self.dir = Path.home() / ".ash_voice"
        self.mode, self.q, self.pending, self.ch, self.err = None, queue.Queue(), None, None, ""
        try:
            self.dir.mkdir(exist_ok=True)
        except OSError:
            pass
        try:
            import edge_tts  # noqa: F401
            self.mode = "edge"
        except ImportError:
            try:
                import pyttsx3  # noqa: F401
                self.mode = "sapi"
            except ImportError:
                self.mode = None
        threading.Thread(target=self._worker, daemon=True).start()

    def status(self):
        return {"edge": "нейроголоса (edge-tts, нужен интернет)", "sapi": "голоса системы (pyttsx3)", None: "не установлено: pip install edge-tts"}[self.mode]

    def path(self, who, text):
        h = self.hashlib.sha1((str(self.mode) + who + text).encode("utf-8")).hexdigest()[:18]
        return self.dir / (h + (".mp3" if self.mode == "edge" else ".wav"))

    def request(self, who, text):
        if self.mode and self.s.get("voice", True) and not self.path(who, text).exists():
            self.q.put((who, text))

    def pregen(self, lines):
        for who, text in lines:
            self.request(who, text)

    def _worker(self):
        while True:
            who, text = self.q.get()
            p = self.path(who, text)
            if p.exists():
                continue
            try:
                if self.mode == "edge":
                    import asyncio
                    import edge_tts
                    voice, rate, pitch = VOICE_PARAMS.get(who, VOICE_PARAMS["Полиция"])

                    async def go():
                        await edge_tts.Communicate(text, voice, rate=rate, pitch=pitch).save(str(p))
                    asyncio.run(go())
                elif self.mode == "sapi":
                    import pyttsx3
                    eng = pyttsx3.init()
                    voices = eng.getProperty("voices")
                    female = who in (NARR, RITA)
                    pick = None
                    for v in voices:
                        blob = (v.id + " " + str(getattr(v, "name", "")) + " " + str(getattr(v, "languages", ""))).lower()
                        if ("ru" in blob or "irina" in blob or "pavel" in blob) and ((("irina" in blob or "female" in blob) and female) or (("pavel" in blob or "male" in blob) and "female" not in blob and not female)):
                            pick = v.id
                            break
                    if pick:
                        eng.setProperty("voice", pick)
                    eng.setProperty("rate", 175 if who != LEV else 150)
                    eng.save_to_file(text, str(p))
                    eng.runAndWait()
            except Exception as e:
                self.err = str(e)[:80]
                if self.mode == "edge":
                    try:
                        import pyttsx3  # noqa: F401
                        self.mode = "sapi"
                    except ImportError:
                        pass

    def say(self, audio, who, text):
        if not (self.mode and self.s.get("voice", True) and audio.ok):
            return
        self.stop(audio)
        p = self.path(who, text)
        if p.exists():
            self.play_file(audio, p)
        else:
            self.pending = (who, text, time.time())
            self.request(who, text)

    def play_file(self, audio, p):
        try:
            snd = audio.pg.mixer.Sound(str(p))
            snd.set_volume(clamp(audio.s["sfx"] * 1.2, 0, 1))
            self.ch = snd.play()
        except Exception as e:
            self.err = str(e)[:80]

    def update(self, audio):
        if self.pending:
            who, text, t0 = self.pending
            p = self.path(who, text)
            if p.exists():
                self.pending = None
                self.play_file(audio, p)
            elif time.time() - t0 > 12:
                self.pending = None

    def active(self):
        return bool(self.ch and self.ch.get_busy()) or self.pending is not None

    def stop(self, audio=None):
        self.pending = None
        if self.ch:
            try:
                self.ch.stop()
            except Exception:
                pass
            self.ch = None


# ============================================================================
# 7. ИГРОВОЙ МИР: ИИ, полиция, оружие, миссии
# ============================================================================
NPC_DMG = {"pistol": 7, "revolver": 14, "smg": 4.5, "shotgun": 4, "rifle": 8}


def wrap_angle(a):
    return (a + math.pi) % TAU - math.pi


def nbrs(node):
    i, j = node
    return [n for n in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)) if 0 <= n[0] < 6 and 0 <= n[1] < 5]


def nearest_node(x, y):
    return (int(clamp(round((x / TILE - 4) / 12.0), 0, 5)), int(clamp(round((y / TILE - 4) / 12.0), 0, 4)))


def bfs_path(a, b):
    prev, q = {a: None}, [a]
    for n in q:
        if n == b:
            break
        for m in nbrs(n):
            if m not in prev:
                prev[m] = n
                q.append(m)
    path, n = [], b
    while n is not None:
        path.append(n)
        n = prev.get(n)
    return path[::-1]


class Game:
    def __init__(self, world, settings, audio, new=False):
        self.w, self.s, self.au = world, settings, audio
        sv = settings["save"]
        if new:
            sv.update(mission=0, money=100, inv={"fists": [0, 0]}, wcur="fists", armor=0)
        sx, sy = world.pois["start"]
        self.p = Player(sx, sy)
        self.money, self.mission = sv["money"], sv["mission"]
        self.p.inv = {k: list(v) for k, v in sv.get("inv", {"fists": [0, 0]}).items()}
        self.p.wcur = sv.get("wcur", "fists") if sv.get("wcur", "fists") in self.p.inv else "fists"
        self.p.armor = float(sv.get("armor", 0))
        self.items, self.grenades, self.skids = [], [], []
        self.shop, self.kills = False, 0
        self.tod, self.rain, self.rain_goal, self.rain_t = 16.0, 0.0, 0.0, 70.0
        self.cars, self.peds, self.bullets, self.fx = [], [], [], []
        self.heat = self.unseen = self.bust = self.shake = self.time = 0.0
        self.state, self.state_t = "play", 0.0
        self.dialog, self.dial_i, self.dial_t, self.dial_cb = None, 0, 0.0, None
        self.step_i, self.sd = 0, {}
        self.banner, self.obj_text, self.obj = None, "", []
        self.msg, self.msg_t = "", 0.0
        self.pop_t = self.cop_t = 0.0
        self.next_mission_t = None
        self.target = None
        self.spawn_parked()
        self.start_mission(new)

    # ------------------------------------------------------------ спавн
    def lane_pos(self, a, b, t):
        ax, ay = self.w.nodes[a]
        bx, by = self.w.nodes[b]
        dx, dy = bx - ax, by - ay
        L = math.hypot(dx, dy)
        dx, dy = dx / L, dy / L
        return ax + (bx - ax) * t - dy * 32, ay + (by - ay) * t + dx * 32, math.atan2(dy, dx)

    def spawn_traffic_car(self, kind=None, near=None, mind=750, maxd=1100):
        for _ in range(60):
            a = (random.randrange(6), random.randrange(5))
            b = random.choice(nbrs(a))
            x, y, ang = self.lane_pos(a, b, random.uniform(0.15, 0.85))
            d = math.hypot(x - self.p.x, y - self.p.y)
            if mind < d < maxd:
                k = kind or random.choice(["sedan", "sedan", "taxi", "van", "sport"])
                c = Car(k, x, y, ang, random.choice(CAR_COLORS) if k != "taxi" else (240, 200, 40))
                c.driver, c.prev, c.dest = "ai", a, b
                c.vx, c.vy = math.cos(ang) * 100, math.sin(ang) * 100
                self.cars.append(c)
                return c
        return None

    def spawn_parked(self):
        sx, sy = self.p.x, self.p.y
        for _ in range(10):
            for _ in range(20):
                a = (random.randrange(6), random.randrange(5))
                b = random.choice(nbrs(a))
                x, y, ang = self.lane_pos(a, b, random.uniform(0.2, 0.8))
                if math.hypot(x - sx, y - sy) < 1000:
                    self.cars.append(Car(random.choice(["sedan", "taxi", "sport", "van"]), x, y, ang, random.choice(CAR_COLORS)))
                    break
        for _ in range(26):
            self.spawn_ped(random.uniform(0, 700))
        for _ in range(8):
            self.spawn_traffic_car(mind=300, maxd=1300)

    def spawn_ped(self, mind=650, maxd=1000, kind="civ"):
        for _ in range(30):
            ang = random.random() * TAU
            d = random.uniform(mind, maxd)
            x, y = self.p.x + math.cos(ang) * d, self.p.y + math.sin(ang) * d
            if self.w.walkable_px(x, y):
                pd = Ped(x, y, kind)
                self.peds.append(pd)
                return pd
        return None

    # ------------------------------------------------------------ сообщения, эффекты, розыск
    def say(self, text, t=3.0):
        self.msg, self.msg_t = text, t

    def spark(self, x, y, n=5, color=(255, 220, 130), speed=140, life=0.35):
        for _ in range(n):
            a, v = random.random() * TAU, random.uniform(0.3, 1) * speed
            self.fx.append(dict(k="spark", x=x, y=y, vx=math.cos(a) * v, vy=math.sin(a) * v, life=life, max=life, c=color, s=2))

    @property
    def wanted(self):
        h = self.heat
        return 0 if h < 1 else 1 if h < 3 else 2 if h < 6 else 3 if h < 10 else 4

    def add_heat(self, v):
        f = {"easy": 0.7, "normal": 1.0, "hard": 1.35}[self.s["police"]]
        before = self.wanted
        self.heat = min(14.0, self.heat + v * f)
        self.unseen = 0.0
        if before == 0 and self.wanted > 0:
            self.say("РОЗЫСК! Полиция выехала", 2.5)

    def hurt_player(self, dmg):
        if self.state != "play":
            return
        self.p.hp -= dmg
        self.shake = min(1.0, self.shake + 0.35)
        if self.p.hp <= 0:
            self.p.hp = 0
            self.state, self.state_t = "wasted", 0.0
            self.au.play("bad")
            if self.p.car:
                self.exit_car(force=True)

    # ------------------------------------------------------------ управление
    def exit_car(self, force=False):
        c = self.p.car
        if not c:
            return
        c.driver = None
        c.thr = c.steer = 0.0
        c.hand = True
        cs, sn = math.cos(c.ang), math.sin(c.ang)
        for side in (-1, 1):
            x, y = c.x - sn * side * 36, c.y + cs * side * 36
            if not self.w.solid_px(x, y):
                self.p.x, self.p.y = x, y
                break
        else:
            self.p.x, self.p.y = c.x, c.y
        self.p.car = None
        self.au.play("door")

    def try_enter(self):
        best, bd = None, 60
        for c in self.cars:
            d = math.hypot(c.x - self.p.x, c.y - self.p.y)
            if d < bd and not c.dead and c.driver != "target" and c.burn <= 0:
                best, bd = c, d
        if not best:
            return
        if best.driver in ("ai", "cop"):
            ped = Ped(best.x, best.y + 30, "civ")
            ped.state, ped.timer = "flee", 5.0
            self.peds.append(ped)
            self.add_heat(2.0 if best.driver == "cop" else 0.8)
            self.say("Автоугон!", 1.5)
        best.driver, best.hand = "player", False
        self.p.car = best
        self.au.play("door")

    def control_foot(self, dt, inp):
        p = self.p
        mx = (1 if inp["right"] else 0) - (1 if inp["left"] else 0)
        my = (1 if inp["down"] else 0) - (1 if inp["up"] else 0)
        sp = 235 if inp["sprint"] else 150
        if mx or my:
            L = math.hypot(mx, my)
            tvx, tvy = mx / L * sp, my / L * sp
            p.walk += dt * (14 if inp["sprint"] else 9)
        else:
            tvx = tvy = 0.0
        p.vx, p.vy = smooth(p.vx, tvx, 14, dt), smooth(p.vy, tvy, 14, dt)
        nx, ny = p.x + p.vx * dt, p.y + p.vy * dt
        r = 8
        if not self.w.solid_px(nx + (r if p.vx > 0 else -r), p.y):
            p.x = nx
        if not self.w.solid_px(p.x, ny + (r if p.vy > 0 else -r)):
            p.y = ny
        for c in self.cars:
            for cx, cy, cr in c.circles():
                d = math.hypot(p.x - cx, p.y - cy)
                if d < cr + 8 and d > 0.01:
                    p.x += (p.x - cx) / d * (cr + 8 - d)
                    p.y += (p.y - cy) / d * (cr + 8 - d)
                    if c.speed() > 110:
                        self.hurt_player(c.speed() * 0.12)
        ax, ay = inp["aim"]
        p.ang = math.atan2(ay - p.y, ax - p.x)
        self.fire_logic(dt, inp)

    def control_car(self, c, inp):
        c.thr = (1 if inp["up"] else 0) - (1 if inp["down"] else 0)
        c.steer = (1 if inp["right"] else 0) - (1 if inp["left"] else 0)
        c.hand = inp["hand"]

    def knock(self, ped, heat):
        if ped.state == "down":
            return
        ped.state, ped.down = "down", 0.0
        self.add_heat(heat)
        self.fx.append(dict(k="star", x=ped.x, y=ped.y, vx=0, vy=-30, life=0.9, max=0.9, c=(255, 230, 120), s=6))

    # ------------------------------------------------------------ ИИ машин
    def lane_target(self, a, b):
        ax, ay = self.w.nodes[a]
        bx, by = self.w.nodes[b]
        dx, dy = bx - ax, by - ay
        L = math.hypot(dx, dy) or 1.0
        return bx - dy / L * 32, by + dx / L * 32

    def obstacle_ahead(self, car):
        c, s = math.cos(car.ang), math.sin(car.ang)
        best = 999.0
        for o in self.cars:
            if o is car or o.dead:
                continue
            rx, ry = o.x - car.x, o.y - car.y
            if abs(rx) > 220 or abs(ry) > 220:
                continue
            al, lat = rx * c + ry * s, abs(-rx * s + ry * c)
            if 0 < al < 190 and lat < 36 and al < best:
                best = al
        for q in self.peds:
            rx, ry = q.x - car.x, q.y - car.y
            if abs(rx) > 220 or abs(ry) > 220 or q.state == "down":
                continue
            al, lat = rx * c + ry * s, abs(-rx * s + ry * c)
            if 0 < al < 150 and lat < 30 and al < best:
                best = al
        if self.p.car is not car and not self.p.car:
            rx, ry = self.p.x - car.x, self.p.y - car.y
            al, lat = rx * c + ry * s, abs(-rx * s + ry * c)
            if 0 < al < 150 and lat < 30:
                best = min(best, al)
        return best

    def drive_ai(self, car, dt):
        if car.rev > 0:
            car.rev -= dt
            car.thr, car.steer = -1.0, -car.steer
            return
        vf = car.vx * math.cos(car.ang) + car.vy * math.sin(car.ang)
        if car.driver == "cop":
            tgt = self.p.car if self.p.car else self.p
            tx, ty, cruise = tgt.x, tgt.y, 420.0
            if self.wanted == 1:
                cruise = 300.0
            ahead = (car.x + math.cos(car.ang) * 90, car.y + math.sin(car.ang) * 90)
            des = math.atan2(ty - car.y, tx - car.x)
            if self.w.solid_px(*ahead):
                des += 0.9 if self.w.solid_px(car.x + math.cos(car.ang + 0.7) * 90, car.y + math.sin(car.ang + 0.7) * 90) is False else -0.9
            dist = math.hypot(tx - car.x, ty - car.y)
            if dist < 130:
                cruise = 140.0
        else:
            if car.dest is None:
                car.prev, car.dest = nearest_node(car.x, car.y), random.choice(nbrs(nearest_node(car.x, car.y)))
            tx, ty = self.lane_target(car.prev, car.dest)
            dx, dy = self.w.nodes[car.dest][0] - car.x, self.w.nodes[car.dest][1] - car.y
            if math.hypot(dx, dy) < 120:
                if car.driver == "target":
                    if car.path:
                        car.prev, car.dest = car.dest, car.path.pop(0)
                    else:
                        car.cruise = 0.0
                else:
                    options = [n for n in nbrs(car.dest) if n != car.prev] or nbrs(car.dest)
                    car.prev, car.dest = car.dest, random.choice(options)
                tx, ty = self.lane_target(car.prev, car.dest)
            cruise = car.cruise
            des = math.atan2(ty - car.y, tx - car.x)
        diff = wrap_angle(des - car.ang)
        car.steer = clamp(diff * 2.6, -1, 1)
        vc = cruise * (0.55 if abs(diff) > 0.6 else 1.0)
        ob = self.obstacle_ahead(car)
        if ob < 190 and car.driver != "cop":
            vc *= clamp((ob - 55) / 120, 0.0, 1.0)
        elif ob < 70 and car.driver == "cop":
            vc *= 0.4
        car.thr = clamp((vc - vf) / 50.0, -1.0, 1.0)
        if abs(vf) < 8 and car.thr > 0.3 and car.cruise > 0:
            car.stuck += dt
            if car.stuck > (1.2 if car.driver == "cop" else 2.8):
                car.rev, car.stuck = 0.9, 0.0
        else:
            car.stuck = 0.0

    def crash(self, c, hit):
        dmg = max(0.0, (hit - 120) * 0.13)
        c.hp -= dmg
        if hit > 130:
            self.au.play("crash", clamp(hit / 380, 0.2, 1.0), 0.12)
            self.spark(c.x, c.y, 6)
            if c is self.p.car:
                self.shake = min(1.0, self.shake + hit / 600)

    def explode(self, c):
        c.dead = True
        self.shake = max(self.shake, 0.8 if math.hypot(c.x - self.p.x, c.y - self.p.y) < 500 else 0.0)
        self.au.play("crash", 1.0)
        for _ in range(26):
            a, v = random.random() * TAU, random.uniform(40, 260)
            self.fx.append(dict(k="spark", x=c.x, y=c.y, vx=math.cos(a) * v, vy=math.sin(a) * v, life=random.uniform(0.4, 0.9), max=0.9, c=random.choice([(255, 200, 80), (255, 120, 40), (90, 90, 90)]), s=random.randint(3, 6)))
        for q in self.peds:
            if math.hypot(q.x - c.x, q.y - c.y) < 130 and q.state != "down":
                self.knock(q, 0.8)
        for o in self.cars:
            if o is not c and math.hypot(o.x - c.x, o.y - c.y) < 130:
                o.hp -= 55
        if math.hypot(self.p.x - c.x, self.p.y - c.y) < 120 and not self.p.car:
            self.hurt_player(45)
        elif self.p.car is c:
            self.hurt_player(100)

    def car_collisions(self, near):
        for i, a in enumerate(near):
            for b in near[i + 1:]:
                if abs(a.x - b.x) > 80 or abs(a.y - b.y) > 80:
                    continue
                for ax, ay, ar in a.circles():
                    for bx, by, br in b.circles():
                        dx, dy = bx - ax, by - ay
                        d = math.hypot(dx, dy)
                        if 0.01 < d < ar + br:
                            nx, ny = dx / d, dy / d
                            ov = ar + br - d
                            ma, mb = a.sp["mass"], b.sp["mass"]
                            fa, fb = mb / (ma + mb), ma / (ma + mb)
                            for cc, f, sg in ((a, fa, -1), (b, fb, 1)):
                                nx2, ny2 = cc.x + sg * nx * ov * f, cc.y + sg * ny * ov * f
                                if not cc.collides(self.w, nx2, ny2, cc.ang):
                                    cc.x, cc.y = nx2, ny2
                            rv = (b.vx - a.vx) * nx + (b.vy - a.vy) * ny
                            if rv < 0:
                                j = -rv * 0.9 / (1 / ma + 1 / mb)
                                a.vx -= nx * j / ma
                                a.vy -= ny * j / ma
                                b.vx += nx * j / mb
                                b.vy += ny * j / mb
                                if -rv > 60:
                                    for cc in (a, b):
                                        cc.hp -= (-rv - 60) * 0.12
                                    self.au.play("crash", clamp(-rv / 300, 0.2, 1.0), 0.12)
                                    self.spark((ax + bx) / 2, (ay + by) / 2, 4)
                                    if self.p.car in (a, b) and (a.driver != "cop" and b.driver != "cop"):
                                        self.add_heat(0.35)
                                    if self.p.car in (a, b):
                                        self.shake = min(1.0, self.shake + 0.2)
                            break

    # ------------------------------------------------------------ люди
    def update_peds(self, dt):
        p = self.p
        pcar = p.car
        for q in self.peds:
            if q.state == "down":
                q.down += dt
                continue
            q.walk += dt * 8
            danger = None
            if pcar and pcar.speed() > 130 and math.hypot(q.x - pcar.x, q.y - pcar.y) < 170:
                danger = pcar
            if q.state != "flee" and danger and q.kind == "civ":
                q.state, q.timer = "flee", 4.0
            if q.kind in ("cop", "gang"):
                self.update_gunman(q, dt)
                continue
            if q.state == "flee":
                q.timer -= dt
                tgt = danger or p
                ang = math.atan2(q.y - tgt.y, q.x - tgt.x)
                q.ang = turn_toward(q.ang, ang, dt * 8)
                q.move(self.w, math.cos(q.ang) * 170, math.sin(q.ang) * 170, dt)
                if q.timer <= 0:
                    q.state = "walk"
            else:
                q.timer -= dt
                if q.timer <= 0:
                    q.ang += random.uniform(-1.4, 1.4)
                    q.timer = random.uniform(1.5, 4.5)
                ox, oy = q.x, q.y
                q.move(self.w, math.cos(q.ang) * 48, math.sin(q.ang) * 48, dt)
                if math.hypot(q.x - ox, q.y - oy) < 0.2:
                    q.ang += math.pi / 2 + random.random()
            if pcar:
                for cx, cy, cr in pcar.circles():
                    if math.hypot(q.x - cx, q.y - cy) < cr + 8 and pcar.speed() > 70:
                        self.knock(q, 1.0)
                        self.au.play("punch", 0.7, 0.1)
                        break

    def update_bullets(self, dt):
        p = self.p
        keep = []
        for b in self.bullets:
            b["life"] -= dt
            if b["life"] <= 0:
                continue
            steps = max(1, int(math.hypot(b["vx"], b["vy"]) * dt / 10))
            dead = False
            for _ in range(steps):
                b["x"] += b["vx"] * dt / steps
                b["y"] += b["vy"] * dt / steps
                if self.w.solid_px(b["x"], b["y"]):
                    self.spark(b["x"], b["y"], 3)
                    dead = True
                    break
                if b["owner"] == 0:
                    for q in self.peds:
                        if q.state != "down" and math.hypot(q.x - b["x"], q.y - b["y"]) < 10:
                            q.hp -= b["dmg"]
                            self.spark(q.x, q.y, 3, (255, 160, 90))
                            self.add_heat(2.5 if q.kind == "cop" else 0.6)
                            if q.hp <= 0:
                                self.knock(q, 1.2)
                            dead = True
                            break
                    if dead:
                        break
                elif not p.car and math.hypot(p.x - b["x"], p.y - b["y"]) < 11:
                    self.hurt_player(b["dmg"])
                    self.spark(p.x, p.y, 3, (255, 160, 90))
                    dead = True
                    break
                for c in self.cars:
                    if (b["owner"] == 0 and c is p.car) or c.dead:
                        continue
                    if abs(c.x - b["x"]) < 45 and abs(c.y - b["y"]) < 45 and any(math.hypot(cx - b["x"], cy - b["y"]) < cr for cx, cy, cr in c.circles()):
                        c.hp -= 6
                        self.spark(b["x"], b["y"], 2)
                        if c is p.car and b["owner"] != 0:
                            self.hurt_player(2)
                        dead = True
                        break
                if dead:
                    break
            if not dead:
                keep.append(b)
        self.bullets = keep

    # ------------------------------------------------------------ полиция
    def update_police(self, dt):
        p = self.p
        w = self.wanted
        cops = [c for c in self.cars if c.driver == "cop"]
        want = (0, 1, 2, 3, 4)[w]
        self.cop_t -= dt
        if len(cops) < want and self.cop_t <= 0:
            c = self.spawn_traffic_car("police", mind=650, maxd=1000)
            self.cop_t = 3.5 if c else 0.4
            if c:
                c.driver = "cop"
        if w == 0:
            for c in cops:
                c.driver, c.cruise, c.prev, c.dest = "ai", 140.0, None, None
            for q in self.peds:
                if q.kind == "cop":
                    q.kind, q.state = "civ", "walk"
        if w >= 2 and self.cop_t <= 1.5 and sum(1 for q in self.peds if q.kind == "cop") < w:
            for c in cops:
                if math.hypot(c.x - p.x, c.y - p.y) < 220 and c.speed() < 90 and random.random() < 0.01:
                    q = Ped(c.x, c.y + 26, "cop")
                    q.hp, q.weapon = 80, self.cop_weapon()
                    self.peds.append(q)
        near = min([math.hypot(c.x - p.x, c.y - p.y) for c in cops] + [math.hypot(q.x - p.x, q.y - p.y) for q in self.peds if q.kind == "cop"] + [9999])
        if w > 0:
            self.unseen = (self.unseen + dt if near > 700 else 0.0) if near < 9999 else self.unseen
            if self.unseen > 5:
                self.heat = max(0.0, self.heat - dt * 0.6)
        bust_near = any(q.kind == "cop" and q.state != "down" and math.hypot(q.x - p.x, q.y - p.y) < 46 for q in self.peds)
        if p.car:
            bust_near = bust_near or any(c.driver == "cop" and math.hypot(c.x - p.x, c.y - p.y) < 85 for c in cops) and p.car.speed() < 55
        elif w and any(c.driver == "cop" and math.hypot(c.x - p.x, c.y - p.y) < 60 for c in cops):
            bust_near = True
        self.bust = self.bust + dt if (bust_near and w > 0 and self.state == "play") else max(0.0, self.bust - dt)
        if self.bust > 1.7 and self.state == "play":
            self.state, self.state_t = "busted", 0.0
            self.au.play("bad")
        if w > 0 and p.car and math.hypot(p.car.x - self.w.pois["spray"][0], p.car.y - self.w.pois["spray"][1]) < 100:
            if self.money >= 60:
                self.money -= 60
                self.heat = 0.0
                p.car.color = random.choice(CAR_COLORS)
                self.say("Автомойка: машину перекрасили, розыск снят (−60$)", 3.5)
                self.au.play("cash")
            elif self.msg_t <= 0:
                self.say("Для автомойки нужно 60$", 2.0)

    def respawn(self, poi, fine):
        p = self.p
        if p.car:
            self.exit_car(force=True)
        p.x, p.y = self.w.pois[poi]
        p.hp, p.vx, p.vy = 100.0, 0.0, 0.0
        self.heat, self.bust, self.unseen = 0.0, 0.0, 0.0
        self.money = max(0, self.money - fine)
        for c in [c for c in self.cars if c.driver == "cop"]:
            c.driver, c.cruise = "ai", 130.0
        self.peds = [q for q in self.peds if q.kind != "cop"]
        self.state = "play"
        if self.step_i < len(MISSIONS[min(self.mission, len(MISSIONS) - 1)]["steps"]) and self.sd.get("follow"):
            self.begin_step()

    # ------------------------------------------------------------ миссии
    def cur_mission(self):
        return MISSIONS[self.mission] if self.mission < len(MISSIONS) else None

    def start_mission(self, intro=False):
        self.step_i, self.sd = 0, {}
        if self.mission >= len(MISSIONS):
            self.obj_text, self.obj = "Свободная поездка по городу. Новые миссии скоро!", []
            return
        if intro and self.mission == 0:
            self.open_dialog(INTRO, self.begin_step)
        else:
            self.begin_step()

    def open_dialog(self, lines, cb=None):
        self.dialog, self.dial_i, self.dial_t, self.dial_cb = lines, 0, 0.0, cb

    def close_dialog(self):
        cb, self.dialog = self.dial_cb, None
        if cb:
            cb()

    def advance_dialog(self):
        if not self.dialog:
            return
        text = self.dialog[self.dial_i][1]
        if self.dial_t < len(text):
            self.dial_t = len(text)
        elif self.dial_i + 1 < len(self.dialog):
            self.dial_i += 1
            self.dial_t = 0.0
        else:
            self.close_dialog()

    def step_done(self):
        self.step_i += 1
        self.begin_step()

    def begin_step(self):
        m = self.cur_mission()
        if m is None:
            return
        if self.step_i >= len(m["steps"]):
            self.money += m["reward"]
            self.banner = ("МИССИЯ ВЫПОЛНЕНА", m["title"], f"+{m['reward']}$", 4.0)
            self.au.play("cash")
            self.mission += 1
            self.obj, self.obj_text = [], ""
            self.next_mission_t = 4.5
            self.save()
            return
        st = m["steps"][self.step_i]
        t = st["t"]
        self.sd = {}
        self.obj_text = st.get("text", "")
        self.obj = []
        if t == "goto":
            x, y = self.w.pois[st["poi"]]
            self.obj = [(x, y, st["r"], (255, 220, 90))]
        elif t == "dialog":
            if st.get("give") == "pistol":
                self.give_weapon("pistol", 24)
                self.say("Получен пистолет (ЛКМ — стрелять, R — перезарядка, 1–8 — оружие)", 4.0)
            if st.get("alert"):
                self.add_heat(st["alert"])
            self.open_dialog(st["lines"], self.step_done)
        elif t == "collect":
            self.sd["i"] = 0
            x, y = self.w.pois[st["pois"][0]]
            self.obj = [(x, y, st["r"], (120, 255, 150))]
        elif t == "escape":
            self.sd["clear"] = 0.0
        elif t == "kill":
            wx, wy = self.w.pois[st["poi"]]
            kinds = ["pistol", "smg", "shotgun", "pistol", "rifle", "smg", "revolver", "pistol"]
            n = 0
            for _ in range(120):
                if n >= st["count"]:
                    break
                a, d = random.random() * TAU, random.uniform(110, 340)
                x, y = wx + math.cos(a) * d, wy + math.sin(a) * d
                if self.w.walkable_px(x, y):
                    q = Ped(x, y, "gang")
                    q.weapon, q.hp, q.color, q.ang = kinds[n % len(kinds)], 75.0, (70, 46, 46), random.random() * TAU
                    self.peds.append(q)
                    n += 1
        elif t == "follow":
            a = nearest_node(*self.w.pois[st["poi_from"]])
            b = nearest_node(*self.w.pois[st["poi_to"]])
            path = bfs_path(a, b)
            nxt = path[1] if len(path) > 1 else a
            x, y, ang = self.lane_pos(a, nxt, 0.5)
            car = Car("sedan", x, y, ang, (150, 40, 40))
            car.driver, car.prev, car.dest, car.path, car.cruise = "target", a, nxt, path[2:], 185.0
            self.cars.append(car)
            self.target = car
            self.sd.update(follow=True, warn=0.0, lost=0.0, done=False)

    def save(self):
        sv = self.s["save"]
        sv.update(mission=self.mission, money=self.money, pistol=1 if self.p.weapon else 0, ammo=self.p.ammo)
        save_settings(self.s)

    def update_mission(self, dt):
        if self.next_mission_t is not None:
            self.next_mission_t -= dt
            if self.next_mission_t <= 0:
                self.next_mission_t = None
                self.start_mission(False)
        if self.banner:
            self.banner = (*self.banner[:3], self.banner[3] - dt)
            if self.banner[3] <= 0:
                self.banner = None
        m = self.cur_mission()
        if m is None or self.step_i >= len(m["steps"]) or self.dialog:
            return
        st, p = m["steps"][self.step_i], self.p
        t = st["t"]
        if t == "goto":
            x, y = self.w.pois[st["poi"]]
            if math.hypot(p.x - x, p.y - y) < st["r"] and (p.car or not st.get("car")):
                if st.get("heat_at"):
                    self.add_heat(4.0)
                self.step_done()
        elif t == "getcar":
            if p.car:
                self.step_done()
        elif t == "collect":
            i = self.sd["i"]
            x, y = self.w.pois[st["pois"][i]]
            if math.hypot(p.x - x, p.y - y) < st["r"]:
                self.money += 120
                self.au.play("cash")
                self.say("+120$", 2.0)
                self.sd["i"] += 1
                if i == st.get("heat_at", -1):
                    self.add_heat(4.0)
                done = self.sd["i"] >= len(st["pois"])
                if not done:
                    nx, ny = self.w.pois[st["pois"][self.sd["i"]]]
                    self.obj = [(nx, ny, st["r"], (120, 255, 150))]
                else:
                    self.obj = []
                self.open_dialog(st["lines"][i], self.step_done if done else None)
        elif t == "escape":
            self.sd["clear"] = self.sd["clear"] + dt if self.wanted == 0 else 0.0
            if self.sd["clear"] > 3.0:
                self.say("Оторвались!", 2.0)
                self.step_done()
        elif t == "kill":
            alive = [q for q in self.peds if q.kind == "gang" and q.state != "down"]
            self.obj = [(q.x, q.y, 26, (255, 90, 90)) for q in alive]
            self.obj_text = f"{st['text']} (осталось {len(alive)})"
            if not alive:
                self.say("Охрана склада уничтожена", 2.5)
                self.step_done()
        elif t == "follow":
            car = self.target
            if car is None or car.dead:
                return
            ref = p.car or p
            d = math.hypot(car.x - ref.x, car.y - ref.y)
            self.obj = [(car.x, car.y, 40, (255, 120, 120))]
            self.sd["warn"] = self.sd["warn"] + dt if d < 230 else max(0.0, self.sd["warn"] - dt)
            self.sd["lost"] = self.sd["lost"] + dt if d > 1050 else max(0.0, self.sd["lost"] - dt)
            if self.sd["warn"] > 2.5 or self.sd["lost"] > 4.0:
                self.say("Борис заметил слежку!" if self.sd["warn"] > 2.5 else "Вы потеряли Бориса из виду", 3.0)
                self.cars.remove(car)
                self.begin_step()
            elif not car.path and car.cruise == 0 and d < 750 and car.speed() < 15:
                self.target = None
                car.driver = None
                self.step_done()

    # ------------------------------------------------------------ оружие
    def wspec(self):
        return WEAPONS[self.p.wcur]

    def give_weapon(self, k, ammo=0):
        p, spec = self.p, WEAPONS[k]
        if k not in p.inv:
            p.inv[k] = [spec["mag"] if spec["kind"] == "gun" else 0, 0]
        if spec["kind"] == "gun":
            p.inv[k][1] += ammo
        elif spec["kind"] == "throw":
            p.inv[k][1] += max(1, ammo)
        p.wcur = k

    def switch_weapon(self, k):
        p = self.p
        if k in p.inv and k != p.wcur and p.reload_t is None and (WEAPONS[k]["kind"] != "throw" or p.inv[k][1] > 0):
            p.wcur, p.cd = k, 0.25
            self.au.play("click", 0.5)

    def cycle_weapon(self, d):
        p = self.p
        have = [k for k in WEAPON_ORDER if k in p.inv and (WEAPONS[k]["kind"] != "throw" or p.inv[k][1] > 0)]
        if p.car or len(have) < 2:
            return
        self.switch_weapon(have[(have.index(p.wcur) + d) % len(have)] if p.wcur in have else have[0])

    def start_reload(self):
        p, w = self.p, self.wspec()
        if w["kind"] == "gun" and p.reload_t is None:
            mag, res = p.inv[p.wcur]
            if mag < w["mag"] and res > 0:
                p.reload_t = 0.0
                self.au.play("reload", 0.8)

    def los(self, x1, y1, x2, y2):
        d = math.hypot(x2 - x1, y2 - y1)
        n = int(d / 18)
        return not any(self.w.solid_px(x1 + (x2 - x1) * i / n, y1 + (y2 - y1) * i / n) for i in range(1, n)) if n > 1 else True

    def fire_logic(self, dt, inp):
        p, w = self.p, self.wspec()
        p.cd = max(0.0, p.cd - dt)
        p.flash = max(0.0, p.flash - dt)
        p.swing = max(0.0, p.swing - dt)
        p.bloom = max(0.0, p.bloom - dt * 0.12)
        if p.reload_t is not None:
            p.reload_t += dt
            if p.reload_t >= w["rel"]:
                mag, res = p.inv[p.wcur]
                take = min(w["mag"] - mag, res)
                p.inv[p.wcur] = [mag + take, res - take]
                p.reload_t = None
            return
        for i, k in enumerate(WEAPON_ORDER):
            if str(i + 1) in inp["pressed"]:
                self.switch_weapon(k)
        if "r" in inp["pressed"]:
            self.start_reload()
        if p.cd > 0:
            return
        w = self.wspec()
        if not (inp["fire"] if w.get("auto") else inp["fire_edge"]):
            return
        kind = w["kind"]
        c, s = math.cos(p.ang), math.sin(p.ang)
        if kind == "melee":
            p.cd, p.swing = w["cd"], 0.22
            self.au.play("swing" if p.wcur == "bat" else "punch", 0.6)
            for q in self.peds:
                if q.state == "down":
                    continue
                dx, dy = q.x - p.x, q.y - p.y
                d = math.hypot(dx, dy)
                if d < w["rng"] and abs(wrap_angle(math.atan2(dy, dx) - p.ang)) < 1.0:
                    q.hp -= w["dmg"]
                    self.spark(q.x, q.y, 3, (255, 200, 140))
                    self.au.play("punch", 0.8, 0.05)
                    if q.hp <= 0 or q.kind == "civ":
                        self.knock(q, 2.5 if q.kind == "cop" else 0.7)
                    break
        elif kind == "throw":
            if p.inv[p.wcur][1] > 0:
                p.inv[p.wcur][1] -= 1
                p.cd = w["cd"]
                ax, ay = inp["aim"]
                dist = clamp(math.hypot(ax - p.x, ay - p.y), 120, 420)
                self.grenades.append(dict(x=p.x, y=p.y, vx=c * dist * 1.12, vy=s * dist * 1.12, t=1.5))
                self.au.play("swing", 0.7)
                if p.inv[p.wcur][1] <= 0:
                    p.wcur = "fists" if "bat" not in p.inv else "bat"
        else:
            mag, res = p.inv[p.wcur]
            if mag <= 0:
                p.cd = 0.25
                self.au.play("empty", 0.6)
                if res > 0:
                    self.start_reload()
                return
            p.inv[p.wcur][0] -= 1
            self.shot_time = self.time
            p.cd, p.flash = w["cd"], 0.07
            self.au.play(w["snd"], 0.9)
            base = w["spread"] + p.bloom + (0.03 if math.hypot(p.vx, p.vy) > 60 else 0.0)
            for _ in range(w["pellets"]):
                a = p.ang + (random.gauss(0, base) if w["pellets"] == 1 else random.uniform(-w["spread"], w["spread"]))
                self.bullets.append(dict(x=p.x + c * 22, y=p.y + s * 22, vx=math.cos(a) * w["speed"], vy=math.sin(a) * w["speed"], life=w["life"], owner=0, dmg=w["dmg"]))
            p.bloom = min(0.12, p.bloom + w["bloom"])
            self.shake = min(1.0, self.shake + (0.16 if p.wcur == "shotgun" else 0.04))
            self.fx.append(dict(k="spark", x=p.x + c * 8, y=p.y + s * 8, vx=-s * 90 + random.uniform(-20, 20), vy=c * 90 + random.uniform(-20, 20), life=0.5, max=0.5, c=(230, 190, 80), s=2))
            loud = 0.5 if p.wcur in ("shotgun", "revolver", "rifle") else 0.3
            self.add_heat(loud if any(math.hypot(q.x - p.x, q.y - p.y) < 420 and q.kind == "civ" for q in self.peds) else 0.06)
            if p.inv[p.wcur][0] <= 0 and p.inv[p.wcur][1] > 0:
                self.start_reload()

    def explode_at(self, x, y, r=150, dmg=130):
        self.au.play("boom", 1.0)
        self.shake = max(self.shake, 0.9 if math.hypot(x - self.p.x, y - self.p.y) < 600 else 0.0)
        for _ in range(34):
            a, v = random.random() * TAU, random.uniform(40, 330)
            self.fx.append(dict(k="spark", x=x, y=y, vx=math.cos(a) * v, vy=math.sin(a) * v, life=random.uniform(0.4, 1.0), max=1.0, c=random.choice([(255, 210, 90), (255, 130, 40), (110, 110, 110)]), s=random.randint(3, 7)))
        self.fx.append(dict(k="flash", x=x, y=y, vx=0, vy=0, life=0.35, max=0.35, c=(255, 230, 160), s=r))
        for q in self.peds:
            d = math.hypot(q.x - x, q.y - y)
            if d < r and q.state != "down":
                q.hp -= dmg * (1 - d / r)
                if q.hp <= 0 or q.kind == "civ":
                    self.knock(q, 1.5)
        for c in self.cars:
            d = math.hypot(c.x - x, c.y - y)
            if d < r + 30 and not c.dead:
                c.hp -= dmg * 0.9 * (1 - d / (r + 30))
        p = self.p
        d = math.hypot(p.x - x, p.y - y)
        if d < r:
            self.hurt_player(dmg * 0.7 * (1 - d / r))
        self.add_heat(2.0)

    def update_grenades(self, dt):
        for g in self.grenades[:]:
            g["t"] -= dt
            nx, ny = g["x"] + g["vx"] * dt, g["y"] + g["vy"] * dt
            if self.w.solid_px(nx, g["y"]):
                g["vx"] *= -0.4
                nx = g["x"]
            if self.w.solid_px(g["x"], ny):
                g["vy"] *= -0.4
                ny = g["y"]
            g["x"], g["y"] = nx, ny
            g["vx"] *= math.exp(-0.9 * dt)
            g["vy"] *= math.exp(-0.9 * dt)
            if g["t"] <= 0:
                self.grenades.remove(g)
                self.explode_at(g["x"], g["y"])

    def drop_item(self, x, y):
        self.items.append(dict(x=x, y=y, kind=random.choice(["ammo", "ammo", "health", "cash"])))

    def pick_items(self):
        p = self.p
        for it in self.items[:]:
            if math.hypot(p.x - it["x"], p.y - it["y"]) < 38:
                if it["kind"] == "ammo":
                    guns = [k for k in p.inv if WEAPONS[k]["kind"] == "gun"]
                    if not guns:
                        continue
                    k = p.wcur if p.wcur in guns else guns[-1]
                    p.inv[k][1] += WEAPONS[k]["ammo_pack"]
                    self.say("+ патроны", 1.5)
                elif it["kind"] == "health":
                    if p.hp >= 100:
                        continue
                    p.hp = min(100.0, p.hp + 30)
                    self.say("+ здоровье", 1.5)
                else:
                    gain = random.randint(40, 120)
                    self.money += gain
                    self.say(f"+{gain}$", 1.5)
                self.items.remove(it)
                self.au.play("cash", 0.6)

    def buy(self, key):
        item = next((i for i in SHOP_ITEMS if i[0] == key), None)
        if not item:
            return False
        p = self.p
        if key == "armor":
            cost = item[2]
        elif key == "medkit":
            cost = item[2]
        elif key in p.inv:
            if WEAPONS[key]["kind"] == "melee":
                self.say("Это оружие у вас уже есть", 1.5)
                return False
            cost = WEAPONS[key]["ammo_price"]
        else:
            cost = WEAPONS[key]["price"]
        if self.money < cost:
            self.say("Не хватает денег", 1.5)
            self.au.play("empty", 0.7)
            return False
        self.money -= cost
        self.au.play("buy")
        if key == "armor":
            p.armor = 100
        elif key == "medkit":
            p.hp = min(100.0, p.hp + 60)
        elif key in p.inv:
            sp = WEAPONS[key]
            if sp["kind"] == "gun":
                p.inv[key][1] += sp["ammo_pack"]
            elif sp["kind"] == "throw":
                p.inv[key][1] += 1
        else:
            self.give_weapon(key, WEAPONS[key].get("ammo_pack", 0) if WEAPONS[key]["kind"] == "gun" else 1)
        return True

    def cop_weapon(self):
        return "pistol" if self.wanted <= 2 else ("smg" if self.wanted == 3 else "rifle")

    def nightness(self):
        if not self.s.get("night", True):
            return 0.0
        t = self.tod
        if 7 <= t <= 17:
            return 0.0
        if 17 < t < 20:
            return (t - 17) / 3.0
        if t >= 20 or t < 5:
            return 1.0
        return (7 - t) / 2.0

    def clock(self):
        return "%02d:%02d" % (int(self.tod), int((self.tod % 1) * 60))

    # ------------------------------------------------------------ вооружённые люди (полиция и бандиты)
    def npc_fire(self, q, spec):
        dmg = NPC_DMG[q.weapon]
        for _ in range(spec["pellets"] if q.weapon == "shotgun" else 1):
            a = q.ang + random.gauss(0, 0.06 + spec["spread"] * 0.6)
            self.bullets.append(dict(x=q.x + math.cos(q.ang) * 16, y=q.y + math.sin(q.ang) * 16, vx=math.cos(a) * spec["speed"] * 0.8, vy=math.sin(a) * spec["speed"] * 0.8,
                                     life=min(0.8, spec["life"]), owner=1 if q.kind == "cop" else 2, dmg=dmg))
        self.au.play(spec["snd"], 0.5, 0.06)
        q.flash = 0.06

    def update_gunman(self, q, dt):
        p = self.p
        tx, ty = (p.car.x, p.car.y) if p.car else (p.x, p.y)
        dx, dy = tx - q.x, ty - q.y
        d = math.hypot(dx, dy)
        q.flash = max(0.0, getattr(q, "flash", 0.0) - dt)
        if q.weapon is None:
            q.weapon = "pistol"
        spec = WEAPONS[q.weapon]
        if q.kind == "gang":
            heard = d < 260 or (self.time - getattr(self, "shot_time", -99.0) < 3.0 and d < 800)
            seen = (d < 600 and self.los(q.x, q.y, tx, ty)) or heard
            q.alert = 4.0 if seen else max(0.0, q.alert - dt)
            if q.alert <= 0:
                q.timer -= dt
                if q.timer <= 0:
                    q.ang += random.uniform(-2, 2)
                    q.timer = random.uniform(1, 3)
                return
        else:
            seen = d < 700
        q.ang = turn_toward(q.ang, math.atan2(dy, dx), dt * 6)
        want = 230 if q.weapon in ("pistol", "revolver") else (170 if q.weapon == "shotgun" else 260)
        c, s = math.cos(q.ang), math.sin(q.ang)
        if d > want + 40 or not seen:
            q.move(self.w, c * 160, s * 160, dt)
        elif d < want - 70:
            q.move(self.w, -c * 120, -s * 120, dt)
        else:
            q.timer -= dt
            if q.timer <= 0:
                q.alert = -q.alert if q.alert else 1.0
                q.timer = random.uniform(0.8, 1.8)
            q.move(self.w, -s * 80 * (1 if q.alert >= 0 else -1), c * 80 * (1 if q.alert >= 0 else -1), dt)
        q.cd -= dt
        if seen and d < 520 and q.cd <= 0 and (q.kind == "gang" or self.wanted >= 2):
            self.npc_fire(q, spec)
            burst = q.weapon in ("smg", "rifle")
            q.cd = random.uniform(0.07, 0.12) if burst and random.random() < 0.8 else spec["cd"] * 2.2 + random.uniform(0.2, 0.7)

    def update_bullets(self, dt):
        p = self.p
        keep = []
        for b in self.bullets:
            b["life"] -= dt
            if b["life"] <= 0:
                continue
            steps = max(1, int(math.hypot(b["vx"], b["vy"]) * dt / 10))
            dead = False
            for _ in range(steps):
                b["x"] += b["vx"] * dt / steps
                b["y"] += b["vy"] * dt / steps
                if self.w.solid_px(b["x"], b["y"]):
                    self.spark(b["x"], b["y"], 3)
                    dead = True
                    break
                if b["owner"] == 0:
                    for q in self.peds:
                        if q.state != "down" and math.hypot(q.x - b["x"], q.y - b["y"]) < 10:
                            q.hp -= b["dmg"]
                            self.spark(q.x, q.y, 3, (255, 160, 90))
                            if q.kind == "cop":
                                self.add_heat(2.5)
                            elif q.kind == "civ":
                                self.add_heat(0.6)
                            if q.hp <= 0:
                                self.knock(q, 1.2 if q.kind == "civ" else 0.0)
                            dead = True
                            break
                    if dead:
                        break
                elif not p.car and math.hypot(p.x - b["x"], p.y - b["y"]) < 11 and self.state == "play":
                    self.hurt_player(b["dmg"])
                    self.spark(p.x, p.y, 3, (255, 160, 90))
                    dead = True
                    break
                for c in self.cars:
                    if (b["owner"] == 0 and c is p.car) or c.dead:
                        continue
                    if abs(c.x - b["x"]) < 45 and abs(c.y - b["y"]) < 45 and any(math.hypot(cx - b["x"], cy - b["y"]) < cr for cx, cy, cr in c.circles()):
                        c.hp -= b["dmg"] * 0.25
                        self.spark(b["x"], b["y"], 2)
                        if c is p.car and b["owner"] != 0:
                            self.hurt_player(b["dmg"] * 0.4)
                        dead = True
                        break
                if dead:
                    break
            if not dead:
                keep.append(b)
        self.bullets = keep

    def knock(self, ped, heat):
        if ped.state == "down":
            return
        ped.state, ped.down = "down", 0.0
        if heat:
            self.add_heat(heat)
        self.fx.append(dict(k="star", x=ped.x, y=ped.y, vx=0, vy=-30, life=0.9, max=0.9, c=(255, 230, 120), s=6))
        if ped.kind in ("cop", "gang"):
            self.kills += 1
            if random.random() < 0.6:
                self.drop_item(ped.x, ped.y)

    def hurt_player(self, dmg):
        if self.state != "play":
            return
        p = self.p
        if p.armor > 0:
            absorbed = min(p.armor, dmg * 0.6)
            p.armor -= absorbed
            dmg -= absorbed
        p.hp -= dmg
        self.shake = min(1.0, self.shake + 0.35)
        if p.hp <= 0:
            p.hp = 0
            self.state, self.state_t = "wasted", 0.0
            self.au.play("bad")
            if p.car:
                self.exit_car(force=True)

    def save(self):
        sv = self.s["save"]
        sv.update(mission=self.mission, money=self.money, inv={k: list(v) for k, v in self.p.inv.items()}, wcur=self.p.wcur, armor=int(self.p.armor))
        save_settings(self.s)

    # ------------------------------------------------------------ главный шаг
    def update(self, dt, inp):
        if self.dialog:
            self.dial_t += dt * 55
            return
        if self.shop:
            return
        self.time += dt
        self.shake = max(0.0, self.shake - dt * 2.0)
        self.msg_t = max(0.0, self.msg_t - dt)
        if self.s.get("night", True):
            self.tod = (self.tod + dt / 40.0) % 24.0
            self.rain_t -= dt
            if self.rain_t <= 0:
                self.rain_goal = random.choice([0.0, 0.0, 1.0, 0.6])
                self.rain_t = random.uniform(70, 160)
        else:
            self.rain_goal = 0.0
        self.rain += (self.rain_goal - self.rain) * min(1.0, dt * 0.3)
        p = self.p
        if self.state != "play":
            self.state_t += dt
            if self.state_t > 2.6:
                if self.state == "wasted":
                    self.respawn("hospital", 100)
                else:
                    self.respawn("police", 200)
            near = [c for c in self.cars if math.hypot(c.x - p.x, c.y - p.y) < 1400]
        else:
            pr = inp["pressed"]
            if "e" in pr and not p.car:
                gx, gy = self.w.pois["gunshop"]
                if math.hypot(p.x - gx, p.y - gy) < 130:
                    self.shop = True
                    return
                self.try_enter()
            elif "f" in pr and p.car:
                self.exit_car()
            if p.car:
                if p.car.burn > 0:
                    self.exit_car(force=True)
                else:
                    self.control_car(p.car, inp)
                    p.x, p.y, p.ang = p.car.x, p.car.y, p.car.ang
                    if "h" in pr:
                        self.au.play("horn", 0.7, 0.3)
            else:
                self.control_foot(dt, inp)
            self.pick_items()
            near = [c for c in self.cars if math.hypot(c.x - p.x, c.y - p.y) < 1400 or c is p.car]
        for c in near:
            if c.dead:
                continue
            if c.driver in ("ai", "cop", "target"):
                self.drive_ai(c, dt)
            c.wet = self.rain
            hit = c.step(dt, self.w)
            if hit > 100:
                self.crash(c, hit)
            if c.drift > 0.55 and c.speed() > 100:
                cs, sn = math.cos(c.ang), math.sin(c.ang)
                for side in (-1, 1):
                    self.skids.append([c.x - cs * 18 - sn * side * 11, c.y - sn * 18 + cs * side * 11, 7.0])
            if 0 < c.hp < 35 and random.random() < 0.22:
                self.fx.append(dict(k="smoke", x=c.x + math.cos(c.ang) * 22, y=c.y + math.sin(c.ang) * 22, vx=random.uniform(-12, 12), vy=random.uniform(-30, -10), life=1.1, max=1.1, c=(120, 120, 126), s=5))
            if c.hp <= 0:
                c.burn += dt
                if random.random() < 0.5:
                    self.fx.append(dict(k="spark", x=c.x + random.uniform(-8, 8), y=c.y + random.uniform(-8, 8), vx=random.uniform(-20, 20), vy=random.uniform(-60, -20), life=0.6, max=0.6,
                                        c=random.choice([(255, 170, 50), (255, 90, 30), (70, 70, 70)]), s=random.randint(3, 6)))
                if c.burn > 3.2:
                    self.explode(c)
        if len(self.skids) > 900:
            del self.skids[:200]
        for sk in self.skids:
            sk[2] -= dt
        if self.skids and self.skids[0][2] <= 0:
            self.skids = [sk for sk in self.skids if sk[2] > 0]
        self.car_collisions([c for c in near if not c.dead])
        self.cars = [c for c in self.cars if not (c.dead and c is not p.car) or c is p.car]
        if p.car and p.car.dead:
            p.car = None
        self.update_peds(dt)
        self.update_bullets(dt)
        self.update_grenades(dt)
        if self.state == "play":
            self.update_police(dt)
        self.update_mission(dt)
        for f in self.fx:
            f["life"] -= dt
            f["x"] += f["vx"] * dt
            f["y"] += f["vy"] * dt
        self.fx = [f for f in self.fx if f["life"] > 0]
        self.peds = [q for q in self.peds if not (q.state == "down" and q.down > 1.2 and q.kind == "civ") and not (q.state == "down" and q.down > 14)]
        self.pop_t -= dt
        if self.pop_t <= 0:
            self.pop_t = 0.4
            self.population()

    def population(self):
        p = self.p
        for q in self.peds[:]:
            if math.hypot(q.x - p.x, q.y - p.y) > 1250 and q.kind == "civ":
                self.peds.remove(q)
        if sum(1 for q in self.peds if q.kind == "civ") < 34:
            self.spawn_ped()
        civ = [c for c in self.cars if c.driver == "ai"]
        for c in self.cars[:]:
            if c.driver in ("ai", None) and c is not self.p.car and not c.dead and math.hypot(c.x - p.x, c.y - p.y) > 1600 and c is not self.target:
                self.cars.remove(c)
        if len(civ) < 14:
            self.spawn_traffic_car()
        if len([c for c in self.cars if c.driver is None]) < 10 and random.random() < 0.3:
            c = self.spawn_traffic_car(mind=700, maxd=1300)
            if c:
                c.driver, c.vx, c.vy = None, 0.0, 0.0


# ============================================================================
# 8. СПРАЙТЫ: машины и люди рисуются кодом
# ============================================================================
import pygame  # noqa: E402

GOLD, CYAN, TXT, MUTED, EDGE, WHITE = (240, 200, 110), (110, 220, 240), (236, 238, 232), (156, 168, 172), (96, 110, 130), (255, 255, 255)
PANEL = (12, 16, 24)


class Canvas:
    def __init__(self, w, h, scale):
        self.w, self.h, self.s = w, h, scale
        self.surf = pygame.Surface((int(w * scale), int(h * scale)), pygame.SRCALPHA)

    def rect(self, x, y, w, h, fill, radius=0, outline=None, ow=0):
        def r(a, b, c, d):
            return pygame.Rect(int(a * self.s), int(b * self.s), max(1, int(c * self.s)), max(1, int(d * self.s)))
        if outline is not None and ow:
            pygame.draw.rect(self.surf, outline, r(x - ow, y - ow, w + 2 * ow, h + 2 * ow), border_radius=int((radius + ow) * self.s))
        pygame.draw.rect(self.surf, fill, r(x, y, w, h), border_radius=int(radius * self.s))

    def done(self, size):
        return pygame.transform.smoothscale(self.surf, size)


_tc: dict = {}


def cached_text(fnt, text, color, outline=None, o=2):
    if not text:
        return pygame.Surface((1, 1), pygame.SRCALPHA)
    key = (id(fnt), text, color, outline, o)
    if key not in _tc:
        if len(_tc) > 700:
            _tc.clear()
        base = fnt.render(text, True, color)
        if outline is None:
            _tc[key] = base
        else:
            pad = o + 3
            img = pygame.Surface((base.get_width() + pad * 2, base.get_height() + pad * 2), pygame.SRCALPHA)
            ol = fnt.render(text, True, outline)
            for dx in (-o, 0, o):
                for dy in (-o, 0, o):
                    if dx or dy:
                        img.blit(ol, (pad + dx, pad + dy))
            img.blit(base, (pad, pad))
            _tc[key] = img
    return _tc[key]


def blit_center(surf, img, x, y):
    surf.blit(img, (x - img.get_width() / 2, y - img.get_height() / 2))


def wrap_text(text, fnt, width):
    lines, cur = [], ""
    for word in text.split(" "):
        test = (cur + " " + word) if cur else word
        if fnt.size(test)[0] <= width or not cur:
            cur = test
        else:
            lines.append(cur)
            cur = word
    return lines + ([cur] if cur else [])


class Sprites:
    def __init__(self):
        self.base, self.rot = {}, {}

    def car_base(self, kind, color):
        key = (kind, color)
        if key in self.base:
            return self.base[key]
        sp = KINDS[kind]
        L, Wd = sp["L"], sp["Wd"]
        cv = Canvas(L + 10, Wd + 10, 3)
        o = 5
        body = (255, 255, 255) if kind == "police" else color
        dark, light = mix(body, (0, 0, 0), 0.5), mix(body, (255, 255, 255), 0.28)
        cv.rect(o, o, L, Wd, dark, radius=10)
        cv.rect(o + 1.6, o + 1.6, L - 3.2, Wd - 3.2, body, radius=9)
        cv.rect(o + L * 0.62, o + 3, L * 0.34, Wd - 6, light, radius=6)
        cab0, cab1 = (0.14, 0.82) if kind == "van" else (0.26, 0.72)
        glass = (36, 52, 74)
        cv.rect(o + L * cab0, o + 3.5, L * (cab1 - cab0), Wd - 7, mix(body, (0, 0, 0), 0.22), radius=5)
        cv.rect(o + L * cab1 - 6, o + 5, 7, Wd - 10, glass, radius=3)
        if kind != "van":
            cv.rect(o + L * cab0 - 1, o + 5, 6, Wd - 10, glass, radius=3)
        cv.rect(o + L * (cab0 + 0.08), o + 5.5, L * (cab1 - cab0 - 0.18), Wd - 11, mix(body, (255, 255, 255), 0.12), radius=4)
        if kind == "sport":
            cv.rect(o + 4, o + Wd / 2 - 3, L - 8, 2.2, (240, 240, 240), radius=1)
            cv.rect(o + 4, o + Wd / 2 + 1, L - 8, 2.2, (240, 240, 240), radius=1)
        if kind == "taxi":
            cv.rect(o + L * 0.43, o + Wd / 2 - 4, 9, 8, (250, 250, 240), radius=2)
            for k in range(6):
                cv.rect(o + 6 + k * 4.5, o + 1.8, 2.4, 2.4, (20, 20, 20))
                cv.rect(o + 6 + k * 4.5, o + Wd - 4.2, 2.4, 2.4, (20, 20, 20))
        if kind == "police":
            cv.rect(o + L * 0.3, o + 2, L * 0.36, 3.2, (20, 20, 26))
            cv.rect(o + L * 0.3, o + Wd - 5.2, L * 0.36, 3.2, (20, 20, 26))
            cv.rect(o + L * 0.46, o + Wd / 2 - 7, 5, 6.5, (230, 40, 40), radius=2)
            cv.rect(o + L * 0.46, o + Wd / 2 + 0.5, 5, 6.5, (50, 100, 255), radius=2)
        for sy in (o + 3, o + Wd - 6):
            cv.rect(o + L - 3.5, sy, 3.2, 3.4, (255, 244, 190), radius=1)
            cv.rect(o + 0.5, sy, 3, 3.4, (200, 30, 30), radius=1)
        img = cv.done((L + 10, Wd + 10)).convert_alpha()
        self.base[key] = img
        return img

    def car(self, kind, color, ang):
        step = int(round(-math.degrees(ang) / 5.0)) % 72
        key = (kind, color, step)
        if key not in self.rot:
            self.rot[key] = pygame.transform.rotozoom(self.car_base(kind, color), step * 5, 1.0).convert_alpha()
        return self.rot[key]

    def ped_base(self, color, hair, frame, armed, cop):
        key = ("p", color, hair, frame, armed, cop)
        if key in self.base:
            return self.base[key]
        if cop:
            color = (50, 80, 160)
        cv = Canvas(28, 28, 3)
        dark = mix(color, (0, 0, 0), 0.5)
        sw = 2.5 if frame else -2.5
        cv.rect(14 + sw - 3, 6, 6, 5, (40, 40, 48), radius=2)
        cv.rect(14 - sw - 3, 17, 6, 5, (40, 40, 48), radius=2)
        cv.rect(8, 5, 11, 18, dark, radius=5)
        cv.rect(9, 6, 9, 16, color, radius=4)
        if armed == 1:
            cv.rect(17, 17, 10, 3, (24, 24, 28), radius=1)
            cv.rect(14, 15, 7, 4, mix(color, (0, 0, 0), 0.2), radius=2)
        elif armed == 2:
            cv.rect(13, 16.5, 15.5, 3.2, (24, 24, 28), radius=1)
            cv.rect(11, 14.5, 7, 4.6, mix(color, (0, 0, 0), 0.2), radius=2)
            cv.rect(15, 11.5, 6, 3.4, mix(color, (0, 0, 0), 0.2), radius=2)
        elif armed == 3:
            cv.rect(15, 16.3, 14, 2.8, (160, 112, 60), radius=1)
            cv.rect(12, 14.5, 6, 4.4, mix(color, (0, 0, 0), 0.2), radius=2)
        else:
            cv.rect(10 + sw * 0.5, 3, 5, 4, mix(color, (0, 0, 0), 0.2), radius=2)
            cv.rect(10 - sw * 0.5, 21, 5, 4, mix(color, (0, 0, 0), 0.2), radius=2)
        pygame.draw.circle(cv.surf, (214, 170, 140), (int(15.5 * 3), int(14 * 3)), 5 * 3)
        pygame.draw.circle(cv.surf, hair if not cop else (30, 40, 90), (int(14 * 3), int(14 * 3)), int(5.2 * 3))
        pygame.draw.circle(cv.surf, (214, 170, 140), (int(16.5 * 3), int(14 * 3)), 3 * 3)
        img = cv.done((28, 28)).convert_alpha()
        self.base[key] = img
        return img

    def ped(self, color, hair, frame, armed, cop, ang):
        step = int(round(-math.degrees(ang) / 15.0)) % 24
        key = ("pr", color, hair, frame, armed, cop, step)
        if key not in self.rot:
            self.rot[key] = pygame.transform.rotozoom(self.ped_base(color, hair, frame, armed, cop), step * 15, 1.0).convert_alpha()
        return self.rot[key]


# ============================================================================
# 9. ОТРИСОВКА МИРА И ИНТЕРФЕЙС
# ============================================================================
class Fonts:
    def __init__(self):
        self.title, self.big, self.mid = font(84), font(40), font(26)
        self.small, self.tiny, self.hud, self.huge = font(19), font(15, False), font(24), font(54)


class Panels:
    def __init__(self):
        self.cache = {}

    def get(self, w, h, accent=False, radius=14, alpha=215):
        key = (w, h, accent, radius, alpha)
        if key not in self.cache:
            pad = 6
            cv = Canvas(w + pad * 2, h + pad * 2, 2)
            if accent:
                cv.rect(pad - 3, pad - 3, w + 6, h + 6, GOLD + (50,), radius=radius + 3)
            cv.rect(pad, pad, w, h, PANEL + (alpha,), radius=radius, outline=GOLD if accent else EDGE, ow=1.5)
            self.cache[key] = cv.done((w + pad * 2, h + pad * 2)).convert_alpha()
        return self.cache[key]


class Btn:
    def __init__(self, bid, rect, label, color=(50, 84, 110), delay=0.0, size="mid"):
        self.id, self.rect, self.label, self.color, self.delay, self.size = bid, rect, label, color, delay, size
        self.h, self.selected, self.visible = 0.0, False, True

    def hit(self, pos):
        return self.visible and self.rect.collidepoint(pos)

    def update(self, dt, mouse):
        self.h += ((1.0 if self.hit(mouse) else 0.0) - self.h) * (1 - math.exp(-dt * 14))

    def draw(self, s, F, t):
        k = ease_back((t - self.delay) / 0.35)
        if k <= 0.02 or not self.visible:
            return
        r0 = self.rect
        rr = pygame.Rect(r0.x, int(r0.y + (1 - min(k, 1.0)) * 24), r0.w, r0.h).inflate(8 * self.h, 8 * self.h)
        pad = 12
        cv = Canvas(rr.w + pad * 2, rr.h + pad * 2 + 6, 2)
        top = mix(self.color, WHITE, 0.2 * self.h + (0.18 if self.selected else 0))
        dark = mix(self.color, (0, 0, 0), 0.5)
        rad = min(rr.h / 2.0, 20)
        cv.rect(pad, pad + 5, rr.w, rr.h, (0, 0, 0, 90), radius=rad)
        cv.rect(pad, pad + 4, rr.w, rr.h, dark, radius=rad)
        cv.rect(pad, pad - self.h * 2, rr.w, rr.h, top, radius=rad, outline=GOLD if self.selected else None, ow=2.2)
        cv.rect(pad + 6, pad + 4 - self.h * 2, rr.w - 12, rr.h * 0.36, mix(top, WHITE, 0.14), radius=rad * 0.7)
        img = cv.done((cv.w, cv.h))
        if k < 1:
            img.set_alpha(int(255 * clamp(k, 0, 1)))
        s.blit(img, (rr.x - pad, rr.y - pad))
        blit_center(s, cached_text(F.mid if self.size == "mid" else F.small, self.label, WHITE, outline=dark, o=2), rr.centerx, rr.centery - self.h * 2)


class Slider:
    def __init__(self, key, rect, vmin, vmax, step, label, fmt, settings):
        self.key, self.rect, self.vmin, self.vmax, self.step, self.label, self.fmt, self.s = key, rect, vmin, vmax, step, label, fmt, settings
        self.drag = False

    def _set(self, x):
        k = clamp((x - self.rect.x) / float(self.rect.w), 0.0, 1.0)
        self.s[self.key] = round(round((self.vmin + (self.vmax - self.vmin) * k) / self.step) * self.step, 4)

    def down(self, pos):
        if self.rect.inflate(20, 30).collidepoint(pos):
            self.drag = True
            self._set(pos[0])
            return True
        return False

    def move(self, pos):
        if self.drag:
            self._set(pos[0])

    def up(self):
        was, self.drag = self.drag, False
        return was

    def draw(self, s, F):
        r = self.rect
        k = clamp((self.s[self.key] - self.vmin) / float(self.vmax - self.vmin), 0.0, 1.0)
        pygame.draw.rect(s, (24, 30, 42), (r.x, r.centery - 4, r.w, 8), border_radius=4)
        pygame.draw.rect(s, GOLD, (r.x, r.centery - 4, int(r.w * k), 8), border_radius=4)
        pygame.draw.circle(s, (250, 236, 200), (int(r.x + r.w * k), r.centery), 11)
        pygame.draw.circle(s, GOLD, (int(r.x + r.w * k), r.centery), 11, 3)
        s.blit(cached_text(F.small, self.label, TXT), (r.x - 360, r.centery - 10))
        s.blit(cached_text(F.small, self.fmt.format(self.s[self.key]), GOLD), (r.right + 22, r.centery - 10))


class Renderer:
    def __init__(self, world, gfx, F):
        self.w, self.gfx, self.F = world, gfx, F
        self.spr = Sprites()
        self.mini_cache = None
        self.glows, self.beams = {}, {}

    def draw_world(self, s, g, cx, cy, vw, vh, t):
        S = Gfx.CH * TILE
        gfx = self.gfx
        for ccy in range(max(0, int(cy // S)), min((MH * TILE) // S + 1, int((cy + vh) // S) + 1)):
            for ccx in range(max(0, int(cx // S)), min((MW * TILE) // S + 1, int((cx + vw) // S) + 1)):
                s.blit(gfx.chunk(ccx, ccy), (ccx * S - cx, ccy * S - cy))
        for ox, oy, r, col in g.obj:
            pulse = 0.5 + 0.5 * math.sin(t * 4)
            x, y = int(ox - cx), int(oy - cy)
            if -300 < x < vw + 300 and -300 < y < vh + 300:
                pygame.draw.circle(s, mix(col, (255, 255, 255), pulse * 0.3), (x, y), int(r), 4)
                pygame.draw.circle(s, col, (x, y), int(r * 0.35 + pulse * 5))
        for sx_, sy_, life in g.skids:
            if -10 < sx_ - cx < vw + 10 and -10 < sy_ - cy < vh + 10:
                pygame.draw.circle(s, mix((24, 24, 28), (64, 66, 74), 1 - clamp(life / 3.0, 0, 1)), (int(sx_ - cx), int(sy_ - cy)), 2)
        for it in g.items:
            if -30 < it["x"] - cx < vw + 30 and -30 < it["y"] - cy < vh + 30:
                x, y = int(it["x"] - cx), int(it["y"] - cy + math.sin(t * 3 + it["x"]) * 2)
                col = {"ammo": (240, 200, 70), "health": (240, 240, 240), "cash": (90, 200, 110)}[it["kind"]]
                pygame.draw.rect(s, (20, 20, 24), (x - 11, y - 8, 22, 17), border_radius=3)
                pygame.draw.rect(s, col, (x - 9, y - 6, 18, 13), border_radius=2)
                if it["kind"] == "health":
                    pygame.draw.rect(s, (220, 50, 50), (x - 6, y - 1, 12, 3))
                    pygame.draw.rect(s, (220, 50, 50), (x - 1, y - 5, 3, 11))
                elif it["kind"] == "ammo":
                    for k_ in range(3):
                        pygame.draw.rect(s, (130, 90, 30), (x - 6 + k_ * 5, y - 4, 3, 8))
                else:
                    blit_center(s, cached_text(self.F.tiny, "$", (20, 70, 30)), x, y)
        for gr in g.grenades:
            x, y = int(gr["x"] - cx), int(gr["y"] - cy)
            pygame.draw.circle(s, (40, 60, 40), (x, y), 6)
            if int(gr["t"] * 8) % 2 == 0:
                pygame.draw.circle(s, (255, 70, 60), (x, y), 3)
        for c in g.cars:
            if not (-120 < c.x - cx < vw + 120 and -120 < c.y - cy < vh + 120):
                continue
            col = c.color if c.hp > 0 else (34, 34, 36)
            img = self.spr.car(c.kind, col, c.ang)
            sh = img.copy()
            sh.fill((0, 0, 0), special_flags=pygame.BLEND_RGB_MULT)
            sh.set_alpha(80)
            s.blit(sh, (c.x - cx - sh.get_width() / 2 + 7, c.y - cy - sh.get_height() / 2 + 9))
            blit_center(s, img, c.x - cx, c.y - cy)
            if c.driver == "cop" and int(t * 6) % 2 == 0:
                pygame.draw.circle(s, (255, 60, 60), (int(c.x - cx + math.cos(c.ang + 1.5) * 8), int(c.y - cy + math.sin(c.ang + 1.5) * 8)), 7)
            elif c.driver == "cop":
                pygame.draw.circle(s, (70, 120, 255), (int(c.x - cx + math.cos(c.ang - 1.5) * 8), int(c.y - cy + math.sin(c.ang - 1.5) * 8)), 7)
            if c.driver in ("player", "ai", "cop", "target") and c.hp > 0:
                for k in (-0.55, 0.55):
                    hx, hy = c.x + math.cos(c.ang) * (c.sp["L"] / 2 + 6) - math.sin(c.ang) * k * 14, c.y + math.sin(c.ang) * (c.sp["L"] / 2 + 6) + math.cos(c.ang) * k * 14
                    pygame.draw.circle(s, (255, 244, 190), (int(hx - cx), int(hy - cy)), 3)
        for q in g.peds + ([g.p] if not g.p.car else []):
            if not (-40 < q.x - cx < vw + 40 and -40 < q.y - cy < vh + 40):
                continue
            is_p = q is g.p
            if is_p:
                img = self.spr.ped((150, 50, 60), (40, 30, 24), int(q.walk) % 2, GUNCLASS[q.wcur], False, q.ang)
            else:
                down = q.state == "down"
                img = self.spr.ped(q.color, q.hair, int(q.walk) % 2, GUNCLASS.get(q.weapon, 1) if q.kind in ("cop", "gang") else 0, q.kind == "cop", q.ang)
                if down:
                    img = img.copy()
                    img.set_alpha(int(255 * max(0.0, 1 - q.down / 1.2)))
            blit_center(s, img, q.x - cx, q.y - cy)
        if g.p.flash > 0 and not g.p.car:
            fs = WEAPONS[g.p.wcur].get("flash", 6)
            pygame.draw.circle(s, (255, 190, 90), (int(g.p.x - cx + math.cos(g.p.ang) * 28), int(g.p.y - cy + math.sin(g.p.ang) * 28)), fs + 3)
            pygame.draw.circle(s, (255, 244, 200), (int(g.p.x - cx + math.cos(g.p.ang) * 28), int(g.p.y - cy + math.sin(g.p.ang) * 28)), fs)
        if g.p.swing > 0 and not g.p.car:
            a0 = g.p.ang - 0.9 + (0.22 - g.p.swing) / 0.22 * 1.8
            pygame.draw.line(s, (240, 240, 230), (g.p.x - cx + math.cos(a0) * 18, g.p.y - cy + math.sin(a0) * 18), (g.p.x - cx + math.cos(a0) * 54, g.p.y - cy + math.sin(a0) * 54), 4)
        for q in g.peds:
            if q.kind in ("cop", "gang") and getattr(q, "flash", 0) > 0:
                pygame.draw.circle(s, (255, 220, 130), (int(q.x - cx + math.cos(q.ang) * 24), int(q.y - cy + math.sin(q.ang) * 24)), 6)
        for b in g.bullets:
            x, y = b["x"] - cx, b["y"] - cy
            pygame.draw.line(s, (255, 236, 150), (x, y), (x - b["vx"] * 0.012, y - b["vy"] * 0.012), 3)
        for f in g.fx:
            k = clamp(f["life"] / f["max"], 0, 1)
            col = mix((20, 20, 24), f["c"], k) if f["k"] == "spark" else f["c"]
            if f["k"] == "smoke":
                pygame.draw.circle(s, mix((66, 68, 76), f["c"], k), (int(f["x"] - cx), int(f["y"] - cy)), int(f["s"] * (1 + (1 - k) * 2.6)))
            elif f["k"] == "flash":
                pygame.draw.circle(s, mix((90, 70, 40), f["c"], k), (int(f["x"] - cx), int(f["y"] - cy)), int(f["s"] * (1 - k) + 6), max(2, int(8 * k)))
            elif f["k"] == "star":
                x, y = int(f["x"] - cx), int(f["y"] - cy)
                for a in range(5):
                    ang = t * 6 + a * TAU / 5
                    pygame.draw.circle(s, col, (int(x + math.cos(ang) * 10), int(y + math.sin(ang) * 6 - 10)), 3)
            else:
                pygame.draw.circle(s, col, (int(f["x"] - cx), int(f["y"] - cy)), max(1, int(f["s"] * (0.4 + k))))

    def glow(self, radius, color):
        key = (radius, color)
        if key not in self.glows:
            surf = pygame.Surface((2 * radius, 2 * radius))
            surf.fill((0, 0, 0))
            for i in range(56):
                k = i / 55.0
                pygame.draw.circle(surf, tuple(int(c * k ** 1.9) for c in color), (radius, radius), int(radius * (1 - k) + 1))
            self.glows[key] = surf
        return self.glows[key]

    def beam(self, ang):
        step = int(round(-math.degrees(ang) / 10.0)) % 36
        if step not in self.beams:
            R = 190
            base = pygame.Surface((2 * R, 2 * R))
            base.fill((0, 0, 0))
            for x in range(0, R, 3):
                k = 1 - x / float(R)
                v = int(150 * k ** 1.6)
                half = 16 + x * 0.34
                pygame.draw.polygon(base, (v, int(v * 0.95), int(v * 0.75)), [(R + x, R - half), (R + x + 3, R - half), (R + x + 3, R + half), (R + x, R + half)])
            self.beams[step] = pygame.transform.rotozoom(base, step * 10, 1.0)
        return self.beams[step]

    def lighting(self, s, g, cx, cy, vw, vh, t):
        """Ночь, фары, уличные фонари, мигалки, вспышки выстрелов и дождь."""
        n = clamp(g.nightness() + g.rain * 0.2, 0.0, 1.0)
        ADD = pygame.BLEND_RGB_ADD
        if n > 0.02:
            s.fill(mix((255, 255, 255), (74, 88, 150), n * 0.92), special_flags=pygame.BLEND_RGB_MULT)
            nq = round(n * 8) / 8.0
            lamp = tuple(int(c * 0.7 * nq) for c in (255, 206, 140))
            for (i, j), (nx, ny) in self.w.nodes.items():
                if not (-300 < nx - cx < vw + 300 and -300 < ny - cy < vh + 300):
                    continue
                for ax in (-98, 98):
                    for ay in (-98, 98):
                        lx, ly = nx + ax - cx, ny + ay - cy
                        s.blit(self.glow(190, lamp), (lx - 190, ly - 190), special_flags=ADD)
                        pygame.draw.circle(s, (255, 238, 196), (int(lx), int(ly)), 4)
            for c in g.cars:
                if c.hp <= 0 or not (-250 < c.x - cx < vw + 250 and -250 < c.y - cy < vh + 250):
                    continue
                if c.driver in ("player", "ai", "cop", "target"):
                    fx_, fy_ = c.x + math.cos(c.ang) * (c.sp["L"] / 2 + 80) - cx, c.y + math.sin(c.ang) * (c.sp["L"] / 2 + 80) - cy
                    b = self.beam(c.ang)
                    bs = b.copy()
                    if nq < 0.99:
                        v = int(255 * nq)
                        bs.fill((v, v, v), special_flags=pygame.BLEND_RGB_MULT)
                    s.blit(bs, (fx_ - bs.get_width() / 2 + math.cos(c.ang) * 0, fy_ - bs.get_height() / 2), special_flags=ADD)
                if c.driver == "cop":
                    col = (170, 30, 30) if int(t * 6) % 2 == 0 else (30, 60, 190)
                    s.blit(self.glow(120, col), (c.x - cx - 120, c.y - cy - 120), special_flags=ADD)
            for x, y, w_, h_, text, col in self.w.signs:
                bx, by = x + w_ / 2 - cx, y + h_ / 2 - cy
                if -400 < bx < vw + 400 and -400 < by < vh + 400 and text in ("НЕОН", "ЕГЕРЬ", "ПОЛИЦИЯ №7", "БОЛЬНИЦА", "МОЙКА", "АВТОСЕРВИС"):
                    s.blit(self.glow(230, tuple(int(c_ * 0.42 * nq) for c_ in col)), (bx - 230, by - 230), special_flags=ADD)
            if g.p.flash > 0 and not g.p.car:
                s.blit(self.glow(150, (170, 130, 70)), (g.p.x - cx - 150, g.p.y - cy - 150), special_flags=ADD)
            for f in g.fx:
                if f["k"] == "flash":
                    s.blit(self.glow(260, (200, 150, 90)), (f["x"] - cx - 260, f["y"] - cy - 260), special_flags=ADD)
        if g.rain > 0.05:
            s.fill((228, 234, 246), special_flags=pygame.BLEND_RGB_MULT)
            for i in range(int(230 * g.rain)):
                x = (i * 137.5 + t * 70) % vw
                y = (i * 89.3 + t * 880 + i * i * 3) % vh
                pygame.draw.line(s, (150, 172, 205), (x, y), (x - 4, y + 15), 1)

    def minimap(self, s, g, x, y, size=190):
        k = 6 / float(TILE)
        px, py = g.p.x * k, g.p.y * k
        view = pygame.Surface((size, size))
        view.fill((16, 24, 34))
        view.blit(self.gfx.mini, (size / 2 - px, size / 2 - py))
        for ox, oy, r, col in g.obj:
            bx, by = size / 2 + (ox * k - px), size / 2 + (oy * k - py)
            bx, by = clamp(bx, 6, size - 6), clamp(by, 6, size - 6)
            pygame.draw.circle(view, col, (int(bx), int(by)), 5)
            pygame.draw.circle(view, (0, 0, 0), (int(bx), int(by)), 5, 1)
        for c in g.cars:
            if c.driver == "cop":
                bx, by = size / 2 + (c.x * k - px), size / 2 + (c.y * k - py)
                if 4 < bx < size - 4 and 4 < by < size - 4:
                    pygame.draw.circle(view, (80, 130, 255) if int(g.time * 5) % 2 else (255, 70, 70), (int(bx), int(by)), 4)
        a = g.p.ang
        c0 = size // 2
        pygame.draw.polygon(view, (255, 240, 180), [(c0 + math.cos(a) * 8, c0 + math.sin(a) * 8), (c0 + math.cos(a + 2.5) * 6, c0 + math.sin(a + 2.5) * 6), (c0 + math.cos(a - 2.5) * 6, c0 + math.sin(a - 2.5) * 6)])
        s.blit(view, (x, y))
        pygame.draw.rect(s, GOLD, (x - 2, y - 2, size + 4, size + 4), 2, border_radius=3)


# ============================================================================
# 10. СЦЕНЫ И ПРИЛОЖЕНИЕ
# ============================================================================
SCAN = {26: "w", 4: "a", 22: "s", 7: "d", 82: "up", 81: "down", 80: "left", 79: "right", 225: "shift", 229: "shift", 44: "space", 8: "e", 9: "f", 11: "h", 43: "tab",
        41: "Escape", 40: "Return", 88: "Return", 20: "q", 21: "r", 30: "1", 31: "2", 32: "3", 33: "4", 34: "5", 35: "6", 36: "7", 37: "8"}


class Scene:
    def __init__(self, app):
        self.app, self.t, self.btns = app, 0.0, []

    def enter(self, **kw):
        self.t = 0.0

    def leave(self):
        pass

    def update(self, dt):
        self.t += dt
        for b in self.btns:
            b.update(dt, self.app.mouse)

    def draw_btns(self, s):
        for b in self.btns:
            b.draw(s, self.app.F, self.t)

    def down(self, pos, button=1):
        for b in self.btns:
            if b.hit(pos):
                self.app.audio.play("click")
                self.click(b.id)
                return True
        return False

    def click(self, bid):
        pass

    def key(self, name, down):
        pass

    def up(self, pos):
        pass

    def move(self, pos):
        pass

    def wheel(self, dy):
        pass

    def back(self):
        self.app.go("menu")


class MenuScene(Scene):
    def enter(self, **kw):
        super().enter()
        a = self.app
        a.audio.set_mode("menu")
        has_save = a.settings["save"]["mission"] > 0 or a.game is not None
        items = [("continue", "Продолжить", (50, 120, 90)), ("new", "Новая игра", (50, 84, 130)), ("settings", "Настройки", (110, 96, 60)), ("controls", "Управление", (60, 100, 130)), ("quit", "Выход", (130, 56, 62))]
        if not has_save:
            items = items[1:]
        self.btns = [Btn(b, pygame.Rect(W // 2 - 200, 300 + i * 66, 400, 54), lab, col, 0.3 + i * 0.07) for i, (b, lab, col) in enumerate(items)]
        self.last = None

    def click(self, bid):
        a = self.app
        if bid == "continue":
            a.go("game", new=False)
        elif bid == "new":
            a.go("game", new=True)
        elif bid == "settings":
            a.settings_back = "menu"
            a.go("settings")
        elif bid == "controls":
            a.controls_back = "menu"
            a.go("controls")
        else:
            a.running = False

    def back(self):
        self.app.running = False

    def update(self, dt):
        super().update(dt)
        hov = next((b.id for b in self.btns if b.h > 0.6), None)
        if hov and hov != self.last:
            self.app.audio.play("hover", 0.5, 0.05)
        self.last = hov

    def draw(self, s):
        A, F = self.app, self.app.F
        t = self.t
        cx = 1000 + t * 40
        cy = 900 + math.sin(t * 0.2) * 120
        A.renderer.draw_world(s, A.menu_game, cx, cy, W, H, t)
        for k in range(3):
            x = (t * (90 + 30 * k) + k * 500) % (W + 300) - 150
            img = A.renderer.spr.car(("sedan", "taxi", "sport")[k], CAR_COLORS[k * 3], 0.0)
            blit_center(s, img, x, 120 + k * 210)
        dim = pygame.Surface((W, H), pygame.SRCALPHA)
        dim.fill((4, 8, 16, 150))
        s.blit(dim, (0, 0))
        k = ease_out(t / 0.8)
        img = cached_text(F.title, "ПЕПЕЛ И ХРОМ", (246, 226, 170), outline=(30, 20, 10), o=5)
        iw, ih = img.get_size()
        shim = img.copy()
        band = pygame.Surface((iw, ih))
        band.fill((0, 0, 0))
        xs = ((t * 0.4) % 1.8 - 0.4) * iw
        for q in range(80):
            v = int(100 * (1 - abs(q - 40) / 40.0))
            x = int(xs + q)
            if 0 <= x < iw:
                pygame.draw.line(band, (v, v, int(v * 0.7)), (x, 0), (x, ih))
        shim.blit(band, (0, 0), special_flags=pygame.BLEND_RGB_ADD)
        s.blit(shim, (W / 2 - iw / 2, 150 - ih / 2 - (1 - k) * 30))
        blit_center(s, cached_text(F.small, "Северная Гавань, осень 1992-го  ·  криминальный экшен с видом сверху", MUTED), W / 2, 238)
        self.draw_btns(s)


GUNCLASS = {"fists": 0, "bat": 3, "pistol": 1, "revolver": 1, "smg": 2, "shotgun": 2, "rifle": 2, "grenade": 1}
POI_NAMES = {"start": "Тюрьма", "club": "Клуб «Неон»", "garage": "Автосервис Рыжова", "police": "Отдел полиции №7", "port": "Порт", "hospital": "Больница", "spray": "Автомойка", "gunshop": "Магазин «Егерь»"}


def keycap(s, F, x, y, label):
    img = cached_text(F.small, label, WHITE)
    w = max(40, img.get_width() + 24)
    pygame.draw.rect(s, (14, 18, 28), (x, y + 4, w, 34), border_radius=8)
    pygame.draw.rect(s, (52, 62, 84), (x, y, w, 34), border_radius=8)
    pygame.draw.rect(s, (130, 150, 186), (x, y, w, 34), 2, border_radius=8)
    blit_center(s, img, x + w / 2, y + 17)
    return w


class ControlsScene(Scene):
    def enter(self, **kw):
        super().enter()
        self.btns = [Btn("back", pygame.Rect(W // 2 - 130, 650, 260, 50), "Назад", (110, 96, 60), 0.3, "small")]

    def click(self, bid):
        a = self.app
        a.go(a.controls_back, new=False)

    def back(self):
        self.click("back")

    def draw(self, s):
        A, F = self.app, self.app.F
        A.renderer.draw_world(s, A.menu_game, 1000 + self.t * 10, 900, W, H, self.t)
        dim = pygame.Surface((W, H), pygame.SRCALPHA)
        dim.fill((4, 8, 16, 200))
        s.blit(dim, (0, 0))
        blit_center(s, cached_text(F.big, "УПРАВЛЕНИЕ", GOLD, outline=(30, 20, 10), o=3), W / 2, 56)
        cols = [("Пешком", [("W A S D", "Ходьба"), ("Shift", "Бег"), ("Мышь", "Прицел"), ("ЛКМ", "Выстрел или удар"), ("R", "Перезарядка"), ("1–8, колесо", "Смена оружия"), ("E", "Машина, магазин")]),
                ("В машине", [("W / S", "Газ и тормоз"), ("A / D", "Руль"), ("Пробел", "Ручник, дрифт"), ("H", "Сигнал"), ("Q / E", "Радиостанция"), ("F", "Выйти из машины")]),
                ("Общее", [("Tab", "Карта города"), ("Esc", "Пауза"), ("F11", "Полный экран"), ("Пробел", "Далее в диалоге")])]
        for ci, (title, rows) in enumerate(cols):
            x0 = 50 + ci * 400
            s.blit(A.P.get(370, 408, False, 16, 200), (x0 - 6, 100 - 6))
            blit_center(s, cached_text(F.mid, title, GOLD), x0 + 185, 132)
            for i, (key, desc) in enumerate(rows):
                y = 164 + i * 47
                w = keycap(s, F, x0 + 14, y, key)
                s.blit(cached_text(F.small, desc, TXT), (x0 + 14 + max(w, 150) + 12, y + 8))
        s.blit(A.P.get(1180, 118, False, 16, 200), (50 - 6, 520 - 6))
        s.blit(cached_text(F.small, "Оружие (клавиши 1–8)", GOLD), (72, 530))
        for i, k in enumerate(WEAPON_ORDER):
            wd = WEAPONS[k]
            x = 72 + (i % 4) * 295
            y = 566 + (i // 4) * 30
            s.blit(cached_text(F.tiny, f"{i + 1}  {wd['name']}", TXT), (x, y))
        self.draw_btns(s)


class SettingsScene(Scene):
    def enter(self, **kw):
        super().enter()
        st = self.app.settings
        spec = [("brightness", 0.5, 1.5, 0.05, "Яркость", "{:.0%}"), ("music", 0.0, 1.0, 0.05, "Громкость радио", "{:.0%}"), ("sfx", 0.0, 1.0, 0.05, "Громкость звуков и голосов", "{:.0%}"),
                ("duck", 0.1, 1.0, 0.05, "Радио во время игры", "{:.0%}")]
        self.sliders = [Slider(k, pygame.Rect(600, 140 + i * 46, 340, 20), lo, hi, step, lab, fmt, st) for i, (k, lo, hi, step, lab, fmt) in enumerate(spec)]
        self.btns = [Btn("controls", pygame.Rect(W // 2 - 290, 640, 270, 50), "Управление", (60, 100, 130), 0.3, "small"), Btn("back", pygame.Rect(W // 2 + 20, 640, 270, 50), "Назад", (110, 96, 60), 0.3, "small")]
        self.opt = {}
        for key, y, ch in (("police", 340, [("easy", "Лёгкая"), ("normal", "Обычная"), ("hard", "Жёсткая")]), ("minimap", 392, [(True, "Мини-карта вкл"), (False, "выкл")]),
                           ("voice", 444, [(True, "Озвучка вкл"), (False, "выкл")]), ("night", 496, [(True, "Ночь и дождь вкл"), (False, "выкл")])):
            for i, (val, lab) in enumerate(ch):
                b = Btn(f"{key}:{val}", pygame.Rect(600 + i * 150, y, 142, 40), lab, (50, 84, 110), 0.15 + i * 0.04, "small")
                self.btns.append(b)
                self.opt[b.id] = (key, val)

    def click(self, bid):
        a = self.app
        if bid == "back":
            save_settings(a.settings)
            a.go(a.settings_back, new=False)
        elif bid == "controls":
            a.controls_back = "settings"
            a.go("controls")
        elif bid in self.opt:
            key, val = self.opt[bid]
            a.settings[key] = val
            save_settings(a.settings)

    def back(self):
        self.click("back")

    def down(self, pos, button=1):
        for sl in self.sliders:
            if sl.down(pos):
                return True
        return super().down(pos)

    def move(self, pos):
        for sl in self.sliders:
            sl.move(pos)

    def up(self, pos):
        if any([sl.up() for sl in self.sliders]):
            save_settings(self.app.settings)

    def update(self, dt):
        super().update(dt)
        for bid, (key, val) in self.opt.items():
            next(b for b in self.btns if b.id == bid).selected = self.app.settings.get(key, True) == val

    def draw(self, s):
        A, F = self.app, self.app.F
        A.renderer.draw_world(s, A.menu_game, 1000 + self.t * 10, 900, W, H, self.t)
        dim = pygame.Surface((W, H), pygame.SRCALPHA)
        dim.fill((4, 8, 16, 190))
        s.blit(dim, (0, 0))
        blit_center(s, cached_text(F.big, "НАСТРОЙКИ", GOLD, outline=(30, 20, 10), o=3), W / 2, 56)
        s.blit(A.P.get(1000, 540, False, 18, 200), (140 - 6, 90 - 6))
        for sl in self.sliders:
            sl.draw(s, F)
        for text, y in (("Сложность полиции", 348), ("Мини-карта", 400), ("Озвучка героев", 452), ("Ночь и погода", 504)):
            s.blit(cached_text(F.small, text, TXT), (230, y))
        s.blit(cached_text(F.tiny, "Озвучка: " + A.voice.status() + ("" if not A.voice.err else "  (ошибка: " + A.voice.err + ")"), MUTED), (230, 556))
        s.blit(cached_text(F.tiny, "Реплики создаются при первом показе и сохраняются на диск, дальше работают без интернета.", MUTED), (230, 580))
        self.draw_btns(s)


class GameScene(Scene):
    def __init__(self, app):
        super().__init__(app)
        self.keys, self.pressed = set(), set()
        self.fire = self.fire_edge = False
        self.camx = self.camy = 0.0
        self.zoom = 1.0
        self.paused = self.map_open = False
        self.last_line, self.last_wanted = None, 0
        self.shop_rows = []
        mk = lambda bid, y, lab, col: Btn(bid, pygame.Rect(W // 2 - 190, y, 380, 54), lab, col)
        self.pause_btns = [mk("resume", 262, "Продолжить", (50, 120, 90)), mk("controls", 328, "Управление", (60, 100, 130)), mk("settings", 394, "Настройки", (110, 96, 60)), mk("menu", 460, "В меню", (130, 56, 62))]

    def enter(self, new=True, **kw):
        super().enter()
        a = self.app
        if new or a.game is None:
            a.game = Game(a.world, a.settings, a.audio, new=new)
        self.keys.clear()
        self.pressed.clear()
        self.fire = self.fire_edge = self.map_open = False
        self.paused = a.game is not None and not new and kw.get("pause", False)
        g = a.game
        self.camx, self.camy = g.p.x - W / 2, g.p.y - H / 2
        self.last_line = None
        a.audio.set_mode("game")
        pairs = list(INTRO) if g.mission == 0 else []
        for m in MISSIONS[g.mission:]:
            for st in m["steps"]:
                pairs += st.get("lines", []) if st["t"] == "dialog" else [ln for grp in st.get("lines", []) for ln in grp] if st["t"] == "collect" else []
        a.voice.pregen(pairs)
        for text in BARKS:
            a.voice.request("Полиция", text)

    def leave(self):
        self.app.game.save()
        self.fire = False
        self.app.voice.stop(self.app.audio)

    def back(self):
        g = self.app.game
        if g.shop:
            g.shop = False
        elif self.map_open:
            self.map_open = False
        else:
            self.paused = not self.paused

    def click(self, bid):
        a = self.app
        if bid == "resume":
            self.paused = False
        elif bid == "controls":
            a.controls_back = "game"
            a.settings_back = "game"
            a.go("controls")
        elif bid == "settings":
            a.settings_back = "game"
            a.go("settings")
        else:
            a.go("menu")

    def down(self, pos, button=1):
        g = self.app.game
        if self.paused:
            return super().down(pos, button)
        if g.shop:
            for rect, key in self.shop_rows:
                if rect.collidepoint(pos):
                    g.buy(key)
            return True
        if g.dialog:
            g.advance_dialog()
            return True
        if button == 1:
            self.fire = self.fire_edge = True
        return False

    def up(self, pos):
        self.fire = False

    def wheel(self, dy):
        g = self.app.game
        if not (self.paused or g.shop or g.dialog) and dy:
            g.cycle_weapon(1 if dy < 0 else -1)

    def key(self, name, down):
        g = self.app.game
        if down:
            if name in ("Return", "space") and g.dialog:
                g.advance_dialog()
                return
            self.keys.add(name)
            self.pressed.add(name)
            if name == "tab":
                self.map_open = not self.map_open
            elif name == "q" and g.p.car:
                self.app.audio.next_station(-1)
            elif name == "e" and g.p.car:
                self.app.audio.next_station(1)
        else:
            self.keys.discard(name)

    def update(self, dt):
        self.t += dt
        a, g = self.app, self.app.game
        for b in self.pause_btns:
            b.update(dt, a.mouse)
        if self.paused:
            return
        k = self.keys
        mx, my = a.mouse
        z = self.zoom
        aim = (self.camx + mx / z, self.camy + my / z)
        inp = dict(up="w" in k or "up" in k, down="s" in k or "down" in k, left="a" in k or "left" in k, right="d" in k or "right" in k, sprint="shift" in k, hand="space" in k,
                   fire=self.fire, fire_edge=self.fire_edge, aim=aim, pressed=self.pressed)
        if g.p.car:
            self.pressed.discard("e") if "e" in self.pressed and False else None
        g.update(dt, inp)
        self.pressed.clear()
        self.fire_edge = False
        p = g.p
        spd = p.car.speed() if p.car else math.hypot(p.vx, p.vy)
        self.zoom = smooth(self.zoom, lerp(1.0, 0.68, clamp(spd / 460.0, 0, 1)) if p.car else 1.0, 2.0, dt)
        z = self.zoom
        vw, vh = W / z, H / z
        tx = p.x + (p.car.vx * 0.35 if p.car else p.vx * 0.2) - vw / 2
        ty = p.y + (p.car.vy * 0.35 if p.car else p.vy * 0.2) - vh / 2
        self.camx, self.camy = smooth(self.camx, tx, 6, dt), smooth(self.camy, ty, 6, dt)
        if g.dialog:
            line = (id(g.dialog), g.dial_i)
            if line != self.last_line:
                self.last_line = line
                who, text = g.dialog[g.dial_i]
                a.voice.say(a.audio, who, text)
        elif self.last_line:
            self.last_line = None
            a.voice.stop(a.audio)
        if g.wanted > 0 and self.last_wanted == 0:
            text = random.choice(BARKS)
            pth = a.voice.path("Полиция", text)
            if pth.exists():
                a.voice.play_file(a.audio, pth)
        self.last_wanted = g.wanted
        a.audio.update(dt, speed01=clamp(spd / 480.0, 0, 1), driving=bool(p.car), siren=any(c.driver == "cop" and math.hypot(c.x - p.x, c.y - p.y) < 700 for c in g.cars),
                       drift=p.car.drift if p.car else 0.0, voice=a.voice.active(), rain=g.rain)

    def draw(self, s):
        A, F, g = self.app, self.app.F, self.app.game
        z = self.zoom
        vw, vh = int(W / z) + 2, int(H / z) + 2
        sx, sy = (random.uniform(-1, 1) * g.shake * 8, random.uniform(-1, 1) * g.shake * 8) if g.shake > 0.02 else (0, 0)
        cx, cy = self.camx + sx, self.camy + sy
        if abs(z - 1.0) < 0.01:
            A.renderer.draw_world(s, g, cx, cy, vw, vh, g.time)
            A.renderer.lighting(s, g, cx, cy, vw, vh, g.time)
        else:
            view = pygame.Surface((vw, vh))
            A.renderer.draw_world(view, g, cx, cy, vw, vh, g.time)
            A.renderer.lighting(view, g, cx, cy, vw, vh, g.time)
            s.blit(pygame.transform.scale(view, (W, H)), (0, 0))
        self.draw_hud(s)
        if g.state != "play":
            k = clamp(g.state_t / 0.8, 0, 1)
            dim = pygame.Surface((W, H), pygame.SRCALPHA)
            dim.fill((0, 0, 0, int(150 * k)))
            s.blit(dim, (0, 0))
            title, col = (("ТЫ ПОГИБ", (230, 70, 70)) if g.state == "wasted" else ("АРЕСТОВАН", (110, 160, 255)))
            blit_center(s, pygame.transform.rotozoom(cached_text(F.title, title, col, outline=(0, 0, 0), o=5), 0, 0.6 + 0.4 * ease_back(k)), W / 2, H / 2)
        if self.map_open:
            self.draw_map(s)
        if g.shop:
            self.draw_shop(s)
        if g.dialog:
            self.draw_dialog(s)
        if self.paused:
            dim = pygame.Surface((W, H), pygame.SRCALPHA)
            dim.fill((0, 4, 10, 160))
            s.blit(dim, (0, 0))
            s.blit(A.P.get(480, 370, True, 18, 232), (W // 2 - 240 - 6, 200 - 6))
            blit_center(s, cached_text(F.big, "ПАУЗА", GOLD, outline=(30, 20, 10), o=3), W // 2, 238)
            for b in self.pause_btns:
                b.draw(s, F, 1.0)

    def draw_dialog(self, s):
        A, F, g = self.app, self.app.F, self.app.game
        who, text = g.dialog[g.dial_i]
        s.blit(A.P.get(1100, 168, True, 18, 238), (90 - 6, H - 210 - 6))
        col = SPEAKER_COLORS.get(who, GOLD)
        pygame.draw.circle(s, mix(col, (0, 0, 0), 0.55), (150, H - 126), 38)
        pygame.draw.circle(s, col, (150, H - 126), 38, 3)
        blit_center(s, cached_text(F.big, who[0], col), 150, H - 128)
        s.blit(cached_text(F.hud, who, col), (216, H - 196))
        shown = text[:int(g.dial_t)]
        for i, line in enumerate(wrap_text(shown, F.small, 920)):
            s.blit(cached_text(F.small, line, TXT), (216, H - 160 + i * 28))
        hint = "Пробел или клик — дальше" if g.dial_t >= len(text) else "..."
        s.blit(cached_text(F.tiny, hint, MUTED), (216 + 700, H - 66))
        if A.voice.active():
            s.blit(cached_text(F.tiny, "озвучка", CYAN), (1060, H - 196))

    def draw_shop(self, s):
        A, F, g = self.app, self.app.F, self.app.game
        p = g.p
        dim = pygame.Surface((W, H), pygame.SRCALPHA)
        dim.fill((0, 4, 10, 170))
        s.blit(dim, (0, 0))
        s.blit(A.P.get(960, 640, True, 18, 238), (160 - 6, 40 - 6))
        blit_center(s, cached_text(F.big, "Магазин «Егерь»", GOLD, outline=(30, 20, 10), o=3), W / 2, 84)
        s.blit(cached_text(F.hud, f"Деньги: {g.money}$", (150, 240, 160)), (190, 116))
        s.blit(cached_text(F.tiny, "Клик — купить. Esc — выйти.", MUTED), (880, 124))
        self.shop_rows = []
        mx, my = A.mouse
        for i, (key, name, price, desc) in enumerate(SHOP_ITEMS):
            y = 156 + i * 56
            r = pygame.Rect(190, y, 900, 50)
            hov = r.collidepoint((mx, my))
            pygame.draw.rect(s, (40, 56, 80) if hov else (24, 32, 48), r, border_radius=10)
            pygame.draw.rect(s, GOLD if hov else EDGE, r, 2, border_radius=10)
            owned = key in p.inv
            if key in ("armor", "medkit"):
                cost, label = price, "Купить"
            elif owned and WEAPONS[key]["kind"] == "melee":
                cost, label = 0, "Уже есть"
            elif owned:
                cost, label = WEAPONS[key]["ammo_price"], "Патроны" if WEAPONS[key]["kind"] == "gun" else "Ещё одна"
            else:
                cost, label = WEAPONS[key]["price"], "Купить"
            s.blit(cached_text(F.small, name, WHITE), (210, y + 5))
            extra = ""
            if owned and WEAPONS.get(key, {}).get("kind") == "gun":
                extra = f"   (в запасе {p.inv[key][1]})"
            s.blit(cached_text(F.tiny, desc + extra, MUTED), (210, y + 29))
            ok = g.money >= cost
            s.blit(cached_text(F.small, f"{label}  {cost}$", (150, 240, 160) if ok else (250, 100, 90)), (880, y + 12))
            self.shop_rows.append((r, key))

    def draw_map(self, s):
        A, F, g = self.app, self.app.F, self.app.game
        dim = pygame.Surface((W, H), pygame.SRCALPHA)
        dim.fill((0, 4, 10, 200))
        s.blit(dim, (0, 0))
        if A.map_img is None:
            A.map_img = pygame.transform.scale(A.gfx.mini, (A.gfx.mini.get_width() * 2, A.gfx.mini.get_height() * 2))
        mw, mh = A.map_img.get_size()
        x0, y0 = (W - mw) // 2, (H - mh) // 2 + 10
        s.blit(A.map_img, (x0, y0))
        pygame.draw.rect(s, GOLD, (x0 - 2, y0 - 2, mw + 4, mh + 4), 2)
        k = 12.0 / TILE
        for name, label in POI_NAMES.items():
            px, py = A.world.pois[name]
            bx, by = x0 + px * k, y0 + py * k
            pygame.draw.circle(s, (255, 255, 255), (int(bx), int(by)), 4)
            blit_center(s, cached_text(F.tiny, label, WHITE, outline=(0, 0, 0), o=1), bx, by - 12)
        for ox, oy, r, col in g.obj:
            pygame.draw.circle(s, col, (int(x0 + ox * k), int(y0 + oy * k)), 7)
            pygame.draw.circle(s, (0, 0, 0), (int(x0 + ox * k), int(y0 + oy * k)), 7, 2)
        for c in g.cars:
            if c.driver == "cop":
                pygame.draw.circle(s, (90, 140, 255) if int(g.time * 5) % 2 else (255, 80, 80), (int(x0 + c.x * k), int(y0 + c.y * k)), 5)
        a, px, py = g.p.ang, x0 + g.p.x * k, y0 + g.p.y * k
        pygame.draw.polygon(s, (255, 240, 180), [(px + math.cos(a) * 11, py + math.sin(a) * 11), (px + math.cos(a + 2.5) * 8, py + math.sin(a + 2.5) * 8), (px + math.cos(a - 2.5) * 8, py + math.sin(a - 2.5) * 8)])
        blit_center(s, cached_text(F.big, "Карта Северной Гавани", GOLD, outline=(30, 20, 10), o=3), W / 2, 40)
        s.blit(cached_text(F.tiny, "Tab — закрыть", MUTED), (W - 140, H - 28))

    def draw_hud(self, s):
        A, F, g = self.app, self.app.F, self.app.game
        p = g.p
        s.blit(A.P.get(300, 108, False, 14, 175), (14, 14))
        s.blit(cached_text(F.huge, f"${g.money}", (150, 240, 160), outline=(0, 0, 0), o=2), (32, 20))
        hc = (120, 230, 140) if p.hp > 50 else ((250, 200, 80) if p.hp > 25 else (250, 80, 70))
        pygame.draw.rect(s, (30, 38, 44), (36, 84, 252, 10), border_radius=5)
        pygame.draw.rect(s, hc, (36, 84, int(252 * p.hp / 100), 10), border_radius=5)
        if p.armor > 0:
            pygame.draw.rect(s, (30, 38, 44), (36, 100, 252, 8), border_radius=4)
            pygame.draw.rect(s, (110, 160, 255), (36, 100, int(252 * p.armor / 100), 8), border_radius=4)
        for i in range(4):
            on = i < g.wanted
            col = (255, 230, 90) if on else (60, 66, 76)
            x = 330 + i * 34
            pygame.draw.polygon(s, col, [(x + 14 * math.cos(-math.pi / 2 + k * TAU / 10) * (1 if k % 2 == 0 else 0.45), 42 + 14 * math.sin(-math.pi / 2 + k * TAU / 10) * (1 if k % 2 == 0 else 0.45)) for k in range(10)])
        if g.bust > 0:
            pygame.draw.rect(s, (30, 38, 44), (330, 66, 136, 8), border_radius=4)
            pygame.draw.rect(s, (110, 160, 255), (330, 66, int(136 * clamp(g.bust / 1.7, 0, 1)), 8), border_radius=4)
        if A.settings["minimap"]:
            A.renderer.minimap(s, g, 24, H - 218)
        weather = "Дождь" if g.rain > 0.3 else ("Ночь" if g.nightness() > 0.6 else "Ясно")
        s.blit(A.P.get(260, 36, False, 14, 170), (W - 290 - 6, 24 - 6))
        blit_center(s, cached_text(F.small, f"{g.clock()}   ·   {weather}", WHITE), W - 160, 42)
        if p.car:
            sp = int(p.car.speed() * 0.25)
            s.blit(A.P.get(210, 80, False, 14, 175), (W - 240 - 6, H - 110 - 6))
            s.blit(cached_text(F.huge, f"{sp}", WHITE, outline=(0, 0, 0), o=2), (W - 226, H - 108))
            s.blit(cached_text(F.small, "км/ч", MUTED), (W - 112, H - 80))
            s.blit(A.P.get(260, 36, False, 14, 170), (W - 290 - 6, 70 - 6))
            blit_center(s, cached_text(F.small, "Радио: " + STATIONS[A.audio.cur], CYAN), W - 160, 88)
            s.blit(cached_text(F.tiny, f"{p.car.sp['name']}   прочность {int(max(0, p.car.hp) / p.car.sp['hp'] * 100)}%", MUTED), (W - 290, 108))
        else:
            w = g.wspec()
            s.blit(A.P.get(360, 120, False, 14, 175), (W - 380 - 6, H - 146 - 6))
            s.blit(cached_text(F.small, w["name"], GOLD), (W - 368, H - 142))
            if w["kind"] == "gun":
                mag, res = p.inv[p.wcur]
                s.blit(cached_text(F.huge, f"{mag:02d}", (255, 90, 80) if mag <= w["mag"] * 0.25 else WHITE, outline=(0, 0, 0), o=2), (W - 368, H - 118))
                s.blit(cached_text(F.hud, f"/ {res}", MUTED), (W - 262, H - 96))
            elif w["kind"] == "throw":
                s.blit(cached_text(F.huge, f"{p.inv[p.wcur][1]}", WHITE, outline=(0, 0, 0), o=2), (W - 368, H - 118))
            else:
                s.blit(cached_text(F.small, "ближний бой", MUTED), (W - 368, H - 106))
            x = W - 368
            for i, k in enumerate(WEAPON_ORDER):
                if k in p.inv and (WEAPONS[k]["kind"] != "throw" or p.inv[k][1] > 0):
                    cur = k == p.wcur
                    pygame.draw.rect(s, GOLD if cur else (50, 60, 80), (x, H - 54, 34, 24), border_radius=5, width=0 if cur else 2)
                    blit_center(s, cached_text(F.tiny, str(i + 1), (20, 20, 20) if cur else TXT), x + 17, H - 42)
                    x += 40
            if p.reload_t is not None:
                bw = int(160 * clamp(p.reload_t / w["rel"], 0, 1))
                pygame.draw.rect(s, (30, 38, 44), (W - 368, H - 160, 160, 8), border_radius=4)
                pygame.draw.rect(s, GOLD, (W - 368, H - 160, bw, 8), border_radius=4)
                s.blit(cached_text(F.tiny, "перезарядка", GOLD), (W - 200, H - 166))
            if w["kind"] != "melee" and not g.dialog and not g.shop:
                mx, my = A.mouse
                rr = 9 + int((p.bloom + (0.03 if math.hypot(p.vx, p.vy) > 60 else 0)) * 260)
                for ddx, ddy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    pygame.draw.line(s, (0, 0, 0), (mx + ddx * (rr - 1), my + ddy * (rr - 1)), (mx + ddx * (rr + 9), my + ddy * (rr + 9)), 4)
                    pygame.draw.line(s, (255, 240, 200), (mx + ddx * rr, my + ddy * rr), (mx + ddx * (rr + 8), my + ddy * (rr + 8)), 2)
            near_shop = math.hypot(p.x - A.world.pois["gunshop"][0], p.y - A.world.pois["gunshop"][1]) < 130
            if near_shop and not g.shop and not g.dialog:
                blit_center(s, cached_text(F.small, "E — магазин «Егерь»", WHITE, outline=(0, 0, 0), o=2), W / 2, H - 150)
        if g.obj_text:
            img = cached_text(F.small, g.obj_text, WHITE, outline=(0, 0, 0), o=2)
            s.blit(A.P.get(img.get_width() + 44, 40, False, 16, 190), (W // 2 - img.get_width() // 2 - 22 - 6, 70 - 6))
            blit_center(s, img, W // 2, 90)
            m = g.cur_mission()
            if m:
                blit_center(s, cached_text(F.tiny, "Миссия: " + m["title"], GOLD), W // 2, 122)
        if g.msg_t > 0:
            blit_center(s, cached_text(F.mid, g.msg, WHITE, outline=(0, 0, 0), o=2), W / 2, H - 190)
        if g.banner:
            b = g.banner
            s.blit(A.P.get(560, 130, True, 18, 220), (W // 2 - 280 - 6, 200 - 6))
            blit_center(s, cached_text(F.mid, b[0], GOLD), W // 2, 235)
            blit_center(s, cached_text(F.big, b[1], WHITE, outline=(0, 0, 0), o=2), W // 2, 275)
            blit_center(s, cached_text(F.hud, b[2], (150, 240, 160)), W // 2, 310)
        for ox, oy, r, col in g.obj[:1]:
            z = self.zoom
            sx, sy = (ox - self.camx) * z, (oy - self.camy) * z
            if not (40 < sx < W - 40 and 40 < sy < H - 40):
                ang = math.atan2(sy - H / 2, sx - W / 2)
                ex, ey = W / 2 + math.cos(ang) * (H / 2 - 60), clamp(H / 2 + math.sin(ang) * (H / 2 - 60), 140, H - 40)
                pygame.draw.polygon(s, col, [(ex + math.cos(ang) * 16, ey + math.sin(ang) * 16), (ex + math.cos(ang + 2.5) * 12, ey + math.sin(ang + 2.5) * 12), (ex + math.cos(ang - 2.5) * 12, ey + math.sin(ang - 2.5) * 12)])


class App:
    def __init__(self):
        pygame.mixer.pre_init(RATE, -16, 1, 512)
        pygame.init()
        pygame.display.set_caption("Пепел и Хром")
        flags = pygame.SCALED | pygame.RESIZABLE
        try:
            self.screen = pygame.display.set_mode((W, H), flags, vsync=1)
        except (pygame.error, TypeError):
            self.screen = pygame.display.set_mode((W, H), flags)
        self.clock = pygame.time.Clock()
        self.settings = load_settings()
        self.settings_back = "menu"
        self.F, self.P = Fonts(), Panels()
        self.mouse, self.running = (0, 0), True
        self.fade_phase, self.fade_t, self.fade_fn = 0, 0.0, None
        self.screen.fill((8, 12, 20))
        blit_center(self.screen, cached_text(self.F.big, "Строим город…", GOLD), W / 2, H / 2)
        pygame.display.flip()
        self.audio = Audio(self.settings)
        self.voice = Voice(self.settings)
        self.map_img, self.controls_back = None, "menu"
        self.world = World()
        self.gfx = Gfx(self.world)
        self.renderer = Renderer(self.world, self.gfx, self.F)
        self.game = None
        self.menu_game = type("MG", (), {"obj": [], "cars": [], "peds": [], "p": type("P", (), {"car": None, "x": 0, "y": 0, "flash": 0, "ang": 0, "wcur": "fists", "swing": 0, "walk": 0})(),
                                         "bullets": [], "fx": [], "time": 0, "skids": [], "items": [], "grenades": []})()
        self.scenes = {"menu": MenuScene(self), "settings": SettingsScene(self), "controls": ControlsScene(self), "game": GameScene(self)}
        self.scene = self.scenes["menu"]
        self.scene.enter()

    def go(self, name, **kw):
        if self.fade_phase == 0:
            self.fade_phase, self.fade_t = 1, 0.0
            self.fade_fn = lambda: self._switch(name, kw)

    def _switch(self, name, kw):
        if self.scene is not self.scenes["game"] or self.game:
            self.scene.leave()
        if name == "game" and kw.get("new") is False and self.scene in (self.scenes["settings"], self.scenes["controls"]) and self.settings_back == "game":
            kw = dict(kw, pause=True)
        self.scene = self.scenes[name]
        self.scene.enter(**kw)

    def update(self, dt):
        self.mouse = pygame.mouse.get_pos()
        if self.fade_phase == 1:
            self.fade_t += dt / 0.18
            if self.fade_t >= 1:
                self.fade_fn()
                self.fade_phase, self.fade_t = 2, 0.0
        elif self.fade_phase == 2:
            self.fade_t += dt / 0.24
            if self.fade_t >= 1:
                self.fade_phase = 0
        self.scene.update(dt)
        self.voice.update(self.audio)
        if self.scene is not self.scenes["game"]:
            self.audio.update(dt)

    def draw(self):
        s = self.screen
        self.scene.draw(s)
        b = self.settings["brightness"]
        if b < 0.99:
            v = int(255 * b)
            s.fill((v, v, v), special_flags=pygame.BLEND_RGB_MULT)
        elif b > 1.01:
            v = int((b - 1) * 120)
            s.fill((v, v, v), special_flags=pygame.BLEND_RGB_ADD)
        if self.fade_phase:
            a = self.fade_t if self.fade_phase == 1 else 1.0 - self.fade_t
            sh = pygame.Surface((W, H))
            sh.fill((2, 4, 8))
            sh.set_alpha(int(255 * clamp(a, 0, 1)))
            s.blit(sh, (0, 0))

    def run(self):
        while self.running:
            dt = min(self.clock.tick(FPS) / 1000.0, 0.05)
            for e in pygame.event.get():
                if e.type == pygame.QUIT:
                    self.running = False
                elif e.type in (pygame.KEYDOWN, pygame.KEYUP):
                    name = SCAN.get(getattr(e, "scancode", -1))
                    down = e.type == pygame.KEYDOWN
                    if down and e.key == pygame.K_F11:
                        pygame.display.toggle_fullscreen()
                    elif name == "Escape":
                        if down and not self.fade_phase:
                            self.scene.back()
                    elif name and not self.fade_phase:
                        self.scene.key(name, down)
                elif self.fade_phase:
                    continue
                elif e.type == pygame.MOUSEBUTTONDOWN and e.button in (1, 3):
                    self.scene.down(e.pos, e.button)
                elif e.type == pygame.MOUSEBUTTONUP and e.button == 1:
                    self.scene.up(e.pos)
                elif e.type == pygame.MOUSEWHEEL:
                    self.scene.wheel(e.y)
                elif e.type == pygame.MOUSEMOTION:
                    self.scene.move(e.pos)
            self.update(dt)
            self.draw()
            pygame.display.flip()
        if self.game:
            self.game.save()
        save_settings(self.settings)
        pygame.quit()


# ============================================================================
# 11. САМОПРОВЕРКА И ЗАПУСК
# ============================================================================
class _SilentAudio:
    def play(self, *a, **k):
        pass


def run_selftest():
    fails, total = [], 0

    def check(c, msg):
        nonlocal total
        total += 1
        if not c:
            fails.append(msg)
            print("FAIL:", msg)
    w = World(3)
    check(w.tile(*w.poi_tile("start")) == PLAZA, "старт на площади")
    for name in ("start", "club", "garage", "police", "port", "hospital", "spray", "boris", "debt1", "debt2", "debt3"):
        check(not w.solid_px(*w.pois[name]), f"точка «{name}» проходима")
    for (i, j), (x, y) in w.nodes.items():
        check(w.tile(int(x // TILE), int(y // TILE)) == ROAD, f"перекрёсток {i},{j} на дороге")
    check(bfs_path((0, 0), (5, 4))[-1] == (5, 4) and len(bfs_path((0, 0), (5, 4))) == 10, "поиск пути по перекрёсткам")
    s = json.loads(json.dumps(DEFAULTS))
    s["save"]["mission"] = 0
    g = Game(w, s, _SilentAudio(), new=True)
    inp = dict(up=False, down=False, left=False, right=False, sprint=False, hand=False, fire=False, fire_edge=False, aim=(0, 0), pressed=set())
    for _ in range(40):
        g.update(0.05, inp)
        if g.dialog:
            while g.dialog:
                g.advance_dialog()
                g.dial_t = 999
    check(len(g.cars) > 6 and len(g.peds) > 10, "город населён машинами и людьми")
    for _ in range(300):
        g.update(0.033, inp)
    check(all(not w.solid_px(c.x, c.y) for c in g.cars if not c.dead), "машины не застревают в стенах")
    x, y = w.pois["boris"]
    g.p.x, g.p.y = x, y
    g.update(0.05, inp)
    check(g.dialog is not None, "у Бори начинается диалог")
    while g.dialog:
        g.dial_t = 999
        g.advance_dialog()
    check("pistol" in g.p.inv and g.p.inv["pistol"][1] >= 24, "получен пистолет")
    car = min([c for c in g.cars if c.driver is None] or g.cars, key=lambda c: math.hypot(c.x - g.p.x, c.y - g.p.y))
    g.p.x, g.p.y = car.x + 30, car.y
    inp["pressed"] = {"e"}
    g.update(0.05, inp)
    inp["pressed"] = set()
    check(g.p.car is not None, "посадка в машину")
    gx, gy = w.pois["garage"]
    g.p.car.x, g.p.car.y = gx, gy
    g.update(0.05, inp)
    check(g.dialog is not None, "миссия 1: доставка в гараж")
    while g.dialog:
        g.dial_t = 999
        g.advance_dialog()
    check(g.money >= 250 and g.mission == 1, "награда и переход к миссии 2")
    g.heat = 0
    g.add_heat(7.0)
    check(g.wanted == 3, "розыск растёт")
    seen_cop = False
    for _ in range(400):
        g.update(0.05, inp)
        seen_cop = seen_cop or any(c.driver == "cop" for c in g.cars)
    check(seen_cop, "приезжает полиция")
    print(f"\nВсе проверки пройдены: {total}" if not fails else f"\nОшибок: {len(fails)} из {total}")
    return 1 if fails else 0


def main():
    if "--selftest" in sys.argv:
        return run_selftest()
    App().run()
    return 0


if __name__ == "__main__":
    sys.exit(main())
