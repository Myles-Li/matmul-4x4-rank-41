"""Check the local links and finite counts in the active-length proof.

Requires Python 3.8 or newer and the sibling rectangles directory.
This does not check any algebraic or geometric arguments.
"""

from collections import Counter
from itertools import product
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent


def check_links():
    links = 0
    for path in sorted(ROOT.glob("*.md")):
        text = path.read_text(encoding="utf-8")
        assert text.count(r"\(") == text.count(r"\)"), path
        assert text.count(r"\[") == text.count(r"\]"), path
        assert not re.search(r"[\u4e00-\u9fff]|\b[a-zA-Z]:\\|file:|/Users/", text)
        for target in re.findall(r"\]\(([^)\s]+)\)", text):
            p = (ROOT / target.split("#")[0]).resolve()
            assert ROOT.parent in p.parents and p.is_file(), (path, target)
            links += 1
    return links


def rectangle32():
    # Sections 1, 4 and 6 of rectangle32.md.
    for t, loss in product(range(32), range(17)):
        if t - loss > 3 or t < loss:
            continue
        if loss >= 2:
            assert t - loss + 2 < 6
        else:
            assert t <= 4
    vertical = [
        (k, e, j)
        for k, e, j in product(range(4, 6), range(1, 9), range(5))
        if 2 * e - j <= 3 * k - 12 and 2 * j <= e
    ]
    assert vertical == [(5, 1, 0), (5, 2, 1)]
    line = [
        (k, b)
        for k, b in product(range(41), range(5))
        if 40 - k >= 32 + b and k >= 4 * (4 - b)
    ]
    assert max(k for k, b in line) == 5
    assert [(k, b) for k, b in line if k == 5] == [(5, 3)]
    return vertical


def column_plane():
    costs = (0, 4, 8, 12, 14, 18, 20, 24, 26)
    remaining = []
    for s in range(2, 5):
        for a, b in product(range(1, s + 2), range(9 - 2 * s)):
            left = costs[8 - b] + a
            right = costs[8 - a] + b
            if left + right <= 40:
                remaining.append((s, a, b))
                assert 8 - b == 2 * s
                if s == 2:
                    assert 16 + a + right > 40
                if s == 3:
                    assert 40 - right - a == 20
    assert remaining == [(2, 2, 4), (2, 3, 4), (3, 4, 2)]
    return remaining


def tangent(c, g):
    for rho, h, j in product(range(c + 1), range(c + 1), range(5)):
        ell = g - rho
        if 0 <= ell <= 2 * j and j + h <= c and g <= h + 2 * (c - rho):
            yield rho, h, j, ell


def row_inequality():
    costs = {6: 20, 7: 22, 8: 24, 9: 25, 10: 28, 11: 29}
    first = []
    strip = []
    for p in range(2, 5):
        for b, g, k in product(range(5 - p), range(p + 1), range(39)):
            if k < g + 4 * (4 - b) or k > 38 - b - costs[10 - g]:
                continue
            if not b:
                assert 38 - k > 18
                continue
            first.append((p, b, g, k))
            assert b == 4 - p
            for t, extra in product(range(k - 4 * p - g + 1), range(3)):
                restored = k + extra
                left = 40 - restored - 3 * p
                if p == 3:
                    assert not t
                    if left >= 16:
                        assert restored == 15
                        assert 1 + costs[9] > 25
                    continue
                if t == 0:
                    if k <= 8 and left >= 26:
                        assert restored == 8
                    continue
                assert t <= 2
                if t == 1 and left < 24:
                    continue
                if restored <= 12:
                    a = restored - (4 * p + t)
                    assert 40 - restored - 2 < costs[min(11, 12 - a)]
                    continue
                assert t == 2 and left <= 21
                strip.append((g, k, restored))
    assert first == [
        (2, 2, 0, 8), (2, 2, 1, 9), (2, 2, 1, 10), (2, 2, 1, 11),
        (2, 2, 2, 10), (2, 2, 2, 11), (2, 2, 2, 12), (3, 1, 3, 15),
    ]
    assert strip == [(1, 11, 13), (2, 12, 13), (2, 12, 14)]
    return strip


def rows(m):
    """Yield necessary tuples (f, r, e, g, n) before the graph tests."""
    # f >= 40-m, f <= 3r <= 12. Also u <= g+8-e <= 14.
    for r in range(1, 5):
        for e in range(r, r + 5):
            delta = e - r
            for f in range(max(1, 40 - m), 3 * r + 1):
                c = m - 40 + f
                for n in range(12, m - 32 + 14 + 1):
                    if n <= 13 and f > e + 1:
                        continue
                    if n <= 15 and f > 2 * e - 2:
                        continue
                    if n == 16 and f > 2 * e:
                        continue
                    u = n + 32 - m
                    for g in range(min(2 * c, 2 * (4 - delta), 7) + 1):
                        if u > g + 8 - e:
                            continue
                        if u > 4 * (4 - delta) - max(0, r - delta):
                            continue
                        yield f, r, e, g, n

def active_length():
    # Equation (2) gives m >= 28 and n <= m-18.
    first = [(m, row) for m in range(28, 38) for row in rows(m)]
    counts = Counter(m for m, row in first)
    assert counts == {37: 36}, counts
    steps = Counter()
    last = []
    for m, (f, r, e, g, n) in first:
        u = n + 32 - m
        if (r == 4 and e == 5 and u == 9 and f > 3) or (r == e == 4 and u >= 11):
            steps["graph"] += 1
            continue
        if r == e == 3 and f >= 7 and u >= 12:
            steps["four slices"] += 1
            continue
        c = m - 40 + f
        assert g > c and f <= 6
        # The absence of a pair in the reverse direction implies (6).
        for rho, h, j, ell in tangent(c, g):
            if ell:
                assert ell + h >= c or 3 * g > 3 * c + ell - 1
            else:
                assert g > c
        if n <= 15:
            # Both orientations have a column-preserving pair.
            steps["reverse test"] += 1
            continue
        last.append((f, r, e, g, n))
    assert steps == {"graph": 5, "four slices": 3, "reverse test": 25}, steps
    assert sorted(last) == [(6, 2, 2, 6, 17), (6, 2, 3, 6, 16), (6, 3, 3, 6, 16)]
    assert list(tangent(3, 6)) == [(0, 0, 3, 6)]
    assert [t for t in last if t[1] == 3] == [(6, 3, 3, 6, 16)]
    return counts, steps, last


def profiles():
    initial = list(rows(38))
    assert len(initial) == 193, len(initial)
    upper = []
    last = []
    for f, r, e, g, n in initial:
        c, u, delta = f - 2, n - 6, e - r
        j = 4 - delta
        if r == e == 3 and f >= 7 and u >= 11:
            continue
        if r == e == 4 and f >= 7 and u >= 10:
            continue
        saturated = r > delta > 0 and u == 4 * j - (r - delta) and g == 2 * j
        if (n, f, r, e, g) == (13, 6, 3, 5, 4):
            assert saturated and (u, j, delta) == (7, 2, 2)
        if saturated and f > 3 * delta:
            continue
        if n >= 16:
            assert f <= 6 and g > c
            # With no pair in the full orientation, this would violate (6).
            for rho, h, j0, ell in tangent(c, g):
                if ell:
                    assert ell + h >= c or 3 * g > 3 * c + ell - 1
        # From this point only the full orientation is under consideration.
        if saturated or (r == 4 and ((e == 4 and u >= 10) or (e == 5 and u >= 8))):
            continue
        if f == 3 * r and r >= 2:
            continue
        if n == 12 and f > e:
            continue
        assert f <= 6
        if g > j + 2 * (4 - r):
            continue
        if g == j + 2 * (4 - r) and j and (f != 6 or j + 4 - r > 3):
            continue
        if n >= 16:
            upper.append((f, r, e, g, n))
            continue
        if g > c:
            for rho, h, j0, ell in tangent(c, g):
                if ell:
                    assert ell + h >= c or 3 * g > 3 * c + ell - 1
            continue
        last.append((f, r, e, g, n))
    assert {(f, g) for f, r, e, g, n in upper} == {(4, 4), (5, 5), (5, 6), (6, 5)}
    assert [p for p in upper if p[0] == 6] == [(6, 3, 3, 5, 16)]
    assert list(tangent(2, 4)) == [(0, 0, 2, 4)]
    assert list(tangent(3, 5)) == [(0, 0, 3, 5), (1, 1, 2, 4)]
    assert list(tangent(3, 6)) == [(0, 0, 3, 6)]
    expected = [
        (f, r, e, f - 2, n)
        for n, f, e, options in [
            (12, 2, 2, (1, 2)),
            (12, 3, 3, (1, 2, 3)),
            (12, 4, 4, (2, 3, 4)),
            (12, 5, 5, (3,)),
            (13, 4, 3, (2, 3)),
            (13, 5, 4, (2, 3, 4)),
            (14, 6, 4, (3,)),
        ]
        for r in options
    ]
    assert sorted(last) == sorted(expected), last
    # The combined proof includes a second table in a different reading order.
    front = ROOT.parent / "systems" / "front.md"
    if front.is_file():
        displayed = []
        for line in front.read_text(encoding="utf-8").splitlines():
            if not re.match(r"^\|\s*\d+\s*\|", line):
                continue
            fields = line.split("|")
            n, f, e, g = map(int, fields[1:5])
            choices = list(map(int, fields[5].split(",")))
            assert len(choices) == int(fields[6])
            displayed.extend((f, r, e, g, n) for r in choices)
        assert sorted(displayed) == sorted(last), displayed
    return Counter(n for f, r, e, g, n in last)


if __name__ == "__main__":
    print("Local links:", check_links())
    print("Inner-three vertical cases:", rectangle32())
    print("Column-plane boundary cases:", column_plane())
    print("Row-plane final strip cases:", row_inequality())
    initial, removed, final = active_length()
    print("Initial counts by active length:", dict(initial))
    print("Excluded before the equality argument:", dict(removed))
    print("Rows for the equality argument:", sorted(final))
    print("Full-column numerical cases by n:", dict(sorted(profiles().items())))
