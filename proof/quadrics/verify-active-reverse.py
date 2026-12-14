"""Independent finite arithmetic for the active-length reverse review.

Python 3.8+, no packages.  This reads the displayed table but does not
import the arithmetic checks in the pencil chapter or prove geometric claims.
"""

from collections import Counter, namedtuple
from itertools import product
from pathlib import Path

Row = namedtuple("Row", "m n f r e g")


def candidates(m):
    # Start with broad ranges from the spaces themselves, even when n or f
    # is already excluded by sharper bounds. Write u for the test dimension.
    for n, r in product(range(12, m + 1), range(1, 5)):
        u = 32 - m + n
        if u > 16:
            break
        for e in range(r, r + 5):
            j = 4 + r - e
            if u > 4 * j - max(r + j - 4, 0):
                continue
            for f in range(1, 3 * r + 1):
                if n <= 15 and 2 * e < f + 2:
                    continue
                if n == 16 and 2 * e < f:
                    continue
                if n <= 13 and f > e + 1:
                    continue
                lower = max(0, u + e - 8)
                upper = min(7, 2 * j, 2 * (m - 40 + f), u)
                for g in range(lower, upper + 1):
                    yield Row(m, n, f, r, e, g)


def tangent_options(row):
    # Enumerate the four ranks in (5), rather than solving for one in
    # terms of the others. Order here is (rho, ell, h, j0).
    m, n, f, r, e, g = row
    c = m - 40 + f
    for rho, ell, h, j0 in product(range(c + 1), range(g + 1),
                                    range(c + 1), range(5)):
        if rho + ell != g or ell > 2 * j0 or j0 + h > c:
            continue
        if g <= h + 2 * (c - rho):
            yield rho, ell, h, j0


def opposite_must_have_pair(row):
    c = row.m - 40 + row.f
    g = row.g
    for _, ell, h, _ in tangent_options(row):
        if ell == 0:
            if g <= c:
                return False
        elif ell + h < c and 3 * (g - c) < ell:
            return False
    return True


def short_check():
    all_short = set()
    for m in range(28, 38):
        all_short.update(candidates(m))
    assert Counter(w.m for w in all_short) == {37: 36}
    rows = set()
    for row in sorted(all_short):
        m, n, f, r, e, g = row
        u = n - 5
        if r == 4 and e == 5 and u == 9 and f >= 4:
            continue
        if r == e == 4 and u >= 11:
            continue
        if r == e == 3 and f >= 7 and u >= 12:
            continue
        assert f <= 6 and g > f - 3 and opposite_must_have_pair(row)
        rows.add(row)
    # Either orientation satisfies the preceding tests. Both then have
    # a column-preserving input pair, so both simultaneous dimensions >= 16.
    long_rows = {w for w in rows if w.n >= 16}
    assert long_rows == {
        Row(37, 16, 6, 2, 3, 6), Row(37, 16, 6, 3, 3, 6),
        Row(37, 17, 6, 2, 2, 6),
    }
    assert all(list(tangent_options(w)) == [(0, 6, 0, 3)] for w in long_rows)
    assert {w.n for w in long_rows if w.r == 3} == {16}
    print("At most 37 active labels:", len(all_short), "initial,",
          len(rows), "after graphs and slices,", len(long_rows), "at equality")


def graph_allowed(row, full):
    m, n, f, r, e, g = row
    assert m == 38
    u, delta, j = n - 6, e - r, 4 - (e - r)
    if r == e == 3 and f >= 7 and u >= 11:
        return False
    if r == e == 4 and (full or f >= 7) and u >= 10:
        return False
    if full and r == 4 and e == 5 and u >= 8:
        return False
    if (r > delta > 0 and u == 4 * j - r + delta and g == 2 * j
            and (full or f > 3 * delta)):
        return False
    return True


def determinant_allowed(row):
    j, b = 4 + row.r - row.e, 4 - row.r
    assert row.f <= 6
    if row.g > j + 2 * b:
        return False
    if j > 0 and row.g == j + 2 * b:
        return row.f == 6 and j + b <= 3
    return True


def read_table():
    path = (Path(__file__).resolve().parents[1] / "pencil" / "profiles.md")
    expected = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.startswith("| 1"):
            continue
        data = [s.strip() for s in line.split("|")[1:-1]]
        n, f, e, g = map(int, data[:4])
        rows = [Row(38, n, f, int(r), e, g) for r in data[4].split(",")]
        assert len(rows) == int(data[5])
        expected.update(rows)
    assert len(expected) == 15
    return expected


def at_38():
    base = set(candidates(38))
    assert len(base) == 193
    # Both orientations before the cubic exclusion.
    high = {w for w in base if w.n >= 16 and graph_allowed(w, False)}
    assert all(w.f <= 6 for w in high)
    assert all(w.g > w.f - 2 and opposite_must_have_pair(w) for w in high)
    full_high = {w for w in high if graph_allowed(w, True)
                 and w.f < 3 * w.r and determinant_allowed(w)}
    assert {w for w in full_high if w.f == 6} == {Row(38, 16, 6, 3, 3, 5)}
    options = {(w.f, w.g): set(tangent_options(w)) for w in full_high
               if w.f < 6}
    assert options == {
        (4, 4): {(0, 4, 0, 2)},
        (5, 5): {(0, 5, 0, 3), (1, 4, 1, 2)},
        (5, 6): {(0, 6, 0, 3)},
    }
    # A full orientation has no input pair by the geometric exclusions.
    # Therefore no opposite orientation has n >= 16, even if deficient.
    # Restrict the final calculation to the cuts explicitly used in
    # profiles.md sections 1-2. No graph cuts for m=37 are applied here.
    found = set()
    saturation = []
    for w in base:
        if w.n >= 16 or (w.n == 12 and w.f > w.e):
            continue
        if w.r == 4 and w.e == 5 and w.n >= 14:
            continue
        assert w.f <= 6
        if w.g > w.f - 2:
            assert opposite_must_have_pair(w)
            continue
        assert w.g == w.f - 2 and w.f == w.n + w.e - 12
        if not determinant_allowed(w):
            continue
        # This surviving numerical boundary is excluded by graphs.md §5.
        # The vertical inequality alone would allow r=3 when n=13, e=5.
        delta = w.e - w.r
        if (w.r > delta > 0 and w.n - 6 == 4 * (4 - delta) - (w.r - delta)
                and w.g == 2 * (4 - delta)):
            saturation.append(w)
            continue
        if w.r == 2 and w.n == 14 and w.f == 6:
            continue
        found.add(w)
    expected = read_table()
    assert saturation == [Row(38, 13, 6, 3, 5, 4)]
    assert found == expected, (sorted(expected - found), sorted(found - expected))
    print("38 active labels:", len(base), "initial,", len(full_high),
          "full high cases before geometry, final counts by n:",
          sorted(Counter(w.n for w in found).items()))


def costs():
    # Costs for dimensions 1 through 8 in 4x2, and 6 through 11 in 4x3.
    c2 = [0, 4, 8, 12, 14, 18, 20, 24, 26]
    c3 = dict(zip(range(6, 12), [20, 22, 24, 25, 28, 29]))
    triples = set()
    for s, k, u in product(range(2, 5), range(9), range(9)):
        if k >= 7 - s and k < 8 and u >= 2 * s:
            if c2[k] + c2[u] + 16 - k - u <= 40:
                triples.add((s, 8 - k, 8 - u))
    assert triples == {(2, 2, 4), (2, 3, 4), (3, 4, 2)}
    for s, a, b in triples:
        if s == 2:
            assert 16 + a + c2[8 - a] + b > 40
        else:
            assert 40 - a - c2[8 - a] - b == 20
    print("Support-plane boundary triples:", sorted(triples))
    rows = set()
    strip = set()
    for p in range(2, 5):
        for g, b in product(range(p + 1), range(5 - p)):
            lo, hi = g + 4 * (4 - b), 38 - b - c3[10 - g]
            for k in range(lo, hi + 1):
                if b == 0:
                    assert 38 - k > 18
                    continue
                rows.add((p, g, b, k))
                assert b == 4 - p
                for t, restored in product(range(k - g - 4 * p + 1),
                                           range(k, k + 3)):
                    left = 40 - restored - 3 * p
                    if p == 3:
                        assert t == 0 and (left < 16 or restored == 15)
                        continue
                    if t == 0:
                        assert k > 8 or left < 26 or (restored == 8 and g == 0)
                        continue
                    assert t in (1, 2)
                    if t == 1 and left < 24:
                        continue
                    a = restored - 8 - t
                    if restored <= 12:
                        assert 40 - restored - 2 < c3[min(11, 12 - a)]
                        continue
                    assert t == 2 and left <= 21
                    strip.add((g, k, restored))
    assert len(rows) == 8
    assert strip == {(1, 11, 13), (2, 12, 13), (2, 12, 14)}
    print("Row inequality:", len(rows), "boundaries, final strip:", sorted(strip))


if __name__ == "__main__":
    short_check()
    at_38()
    costs()
