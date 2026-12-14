"""Finite checks for Sections 76, 83 and 97–99. Use Python without optimization."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
import argparse
import re


def rank_mod(rows, prime=101):
    """A nonzero minor modulo a prime is a nonzero integer minor."""
    pivots = {}
    for row in rows:
        a = {i: v % prime for i, v in enumerate(row) if v % prime}
        while a:
            i = min(a)
            scale = a[i]
            if i not in pivots:
                inv = pow(scale, -1, prime)
                pivots[i] = {j: inv * x % prime for j, x in a.items()}
                break
            for j, v in pivots[i].items():
                w = (a.get(j, 0) - scale * v) % prime
                if w:
                    a[j] = w
                else:
                    a.pop(j, None)
    return len(pivots)


def unit(i):
    return tuple(int(i == j) for j in range(4))


def add(a, b, s=1):
    return tuple(x + s*y for x, y in zip(a, b, strict=True))


def outer(a, b):
    return tuple(x*y for x, y in product(a, b))


def mul(a, b):
    return tuple(sum(a[4*i+j]*b[4*j+k] for j in range(4))
                 for i, k in product(range(4), repeat=2))


def pairs():
    e = list(map(unit, range(4)))
    inner = [(a, b) for a, b in product(e, repeat=2) if a != b]
    inner.extend((add(a, b), add(a, b, -1)) for a, b in zip(e, e[1:]))
    assert len(inner) == 15 and rank_mod(outer(*x) for x in inner) == 15
    zeros = []
    for (a, b), i, j in product(inner, e, e):
        x, y = outer(i, a), outer(b, j)
        assert not any(mul(x, y))
        zeros.append(outer(x, y))
    assert len(zeros) == rank_mod(zeros) == 240

    basis = e[1:] + [add(e[0], e[1])]
    readings = []
    for (a, b), u, v in product(inner, basis, basis):
        k = next(i for i in range(4) if not a[i] and not b[i])
        for s, t in product((-1, 1), repeat=2):
            x = add(outer(e[0], e[k]), outer(u, a), s)
            y = add(outer(e[k], e[0]), outer(b, v), t)
            assert max(map(abs, x+y)) == 1
            for m in (x, y):
                # The displayed construction is a sum of two rank-one matrices.
                assert rank_mod([m[j:j+4] for j in range(0, 16, 4)]) == 2
            assert mul(x, y) == outer(e[0], e[0])
            readings.append(outer(x, y))
    assert len(readings) == 960
    assert rank_mod(add(r, readings[0], -1) for r in readings[1:]) == 240
    # Both spans have dimension at most 240 over Q since multiplication is onto.
    print("Zero-product test rank 240. Constant-product affine dimension 240.")


def scalar_checks():
    def cubics(a):
        return [(a, 1, 0, 0), (0, a, 1, 0), (0, 1, a, 0), (0, 0, 1, a)]
    assert rank_mod(cubics(1)) == 3 and cubics(1)[1] == cubics(1)[2]
    assert rank_mod(cubics(2)) == 4
    weights = [(-2, Q(1)), (Q(1, 3), Q(2)), (Q(8, 3), Q(1, 2))]
    assert [sum(c*s**k for c, s in weights) for k in range(4)] == [1, 0, 0, 1]
    assert set(i+4*k for i, k in product(range(4), repeat=2)) == set(range(16))
    for p in (5, 13, 17, 29, 37, 41):
        assert all(p % i for i in range(2, isqrt(p)+1))
        t = Q(1-p, 4)
        assert 2+t and (1+2*t)**2 - 4*(2+t)*t == p
        for x in (0, -1, -t):
            assert x**3 != (x+1)**2*(x+t)
    assert [d for d in range(48) for t in range(16)
            if d >= t+16*(17-t)] == [47]
    print("Cubic coefficients, interpolation, six discriminants and cell count checked.")


def blocks(path=None):
    """Optionally compare with a text extraction of the printed table on pages 2–7."""
    text = Path(__file__).with_name("restrictions.md").read_text(encoding="utf8")
    rows, columns, labels = [], [], []
    for line in text.splitlines():
        if re.match(r"^\| \d+, \d+ \|", line):
            i, j, a, b, c, d, box = map(int, re.findall(r"\d+", line))
            rows.extend([i, j])
            columns.extend([(a, b), (c, d)])
            labels.append(box)
    assert len(set(rows)) == len(set(columns)) == 16
    assert len(set(labels)) == 8 and all(1 <= x <= 46 for x in labels)
    if path:
        raw = path.read_text(encoding="utf8")
        marks = list(re.finditer(r"(?m)^\s*t\s*=\s*(\d+)\s*$", raw))
        assert [int(x[1]) for x in marks] == list(range(1, 47))
        terms = []
        for i, mark in enumerate(marks):
            chunk = raw[mark.end():marks[i+1].start() if i < 45 else None]
            grid = [line.split() for line in chunk.splitlines() if len(line.split()) == 12][:4]
            assert len(grid) == 4
            terms.append([[Q(row[4*j+k]) for row in grid for k in range(4)] for j in range(3)])
    singles = empty = 0
    for i, r in enumerate(rows):
        for j, (b, c) in enumerate(columns):
            target = r % 4 == b // 4 and c == 4*(r//4)+b % 4
            if i//2 > j//2:
                continue
            assert target == (i == j)
            if i > j:
                continue
            if i//2 == j//2:
                singles += 1
                expected = {labels[i//2]}
            else:
                empty += 1
                expected = set()
            if path:
                support = {k for k, (out, left, right) in enumerate(terms, 1)
                           if out[c] and left[r] and right[b]}
                assert support == expected, (i, j, support, expected)
    assert (singles, empty) == (24, 112)
    print("Target on eight blocks checked.",
          "24 singleton and 112 empty supports checked." if path else
          "Supply --table to compare the external support data.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="Smirnov table in UTF-8, one heading t = j per term and four rows of twelve entries")
    args = parser.parse_args()
    scalar_checks()
    pairs()
    blocks(args.table)
