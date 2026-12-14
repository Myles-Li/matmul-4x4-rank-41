"""Finite checks in the appendix on signed determinants and generic weights.

Run with Python 3.8+ in any directory. No external libraries or files.
The three weights are generated after the thirty products from the same
fixed integer stream. Ranks modulo 1009 certify rational lower bounds.
"""

from itertools import combinations
from math import comb
from random import Random


P = 1009
EDGES = tuple(combinations(range(16), 2))


def rank_mod(rows):
    """Return the rank by pivoting on the first nonzero entry of each row."""
    basis = {}
    for row in rows:
        x = [v % P for v in row]
        for i in range(len(x)):
            if x[i] == 0:
                continue
            if i not in basis:
                inv = pow(x[i], -1, P)
                basis[i] = [v * inv % P for v in x[i:]]
                break
            scale = x[i]
            x[i:] = [(u - scale * v) % P for u, v in zip(x[i:], basis[i])]
    return len(basis)


def padding_check():
    assert all(P % d for d in range(2, 32))
    rng = Random(470031)

    def vector():
        return [rng.randrange(1, P) for _ in range(16)]

    products = [(vector(), vector()) for _ in range(30)]
    weights = [vector() for _ in range(3)]
    stacked = []
    for a, t in enumerate(weights):
        block = [[t[j] * u[i] * v[j] - t[i] * u[j] * v[i]
                  for u, v in products] for i, j in EDGES]
        assert rank_mod(block) == 30
        for s, (i, j) in enumerate(EDGES):
            row = [0] * 330
            row[2*s:2*s+2] = [t[j], -t[i]]
            start = 240 + 30*a
            row[start:start+30] = [-value for value in block[s]]
            stacked.append(row)
    assert len(stacked) == 360 and rank_mod(stacked) == 300
    print("Three individual ranks: 30 each. Stacked rank: 300 modulo 1009.")


def partitions(total, least=1):
    if not total:
        yield ()
    for first in range(least, total + 1):
        for part in partitions(total - first, first):
            yield (first,) + part


def small_weights():
    """Integer relaxation of (4). An edge-only block costs zero in c."""
    for k in [16, 17, 18]:
        m = 31 - k
        budget = 31 - 2*m
        options = set()
        for c in range(budget + 1):
            for sizes in partitions(c):
                nodes = tuple(t + 2 for t in sizes)
                gain = sum(n * min(3, n-1) - 2 - 4*(n-2) for n in nodes)
                for delta in range(budget - c + 1):
                    for s in range(budget - c - delta + 1):
                        for p in range(m + delta):
                            if len(nodes) > m + delta - p:
                                continue
                            excess = gain - (6*m - 76 + 2*delta + 2*p + 4*s)
                            if excess < 0:
                                continue
                            options.add((nodes, delta, s, p, excess))
                            assert k == 18 and delta <= 1 and s == 0
                            if not delta:
                                # One unit of p or one missing edge costs two.
                                assert 2*nodes.count(4) > 2*p + excess
                            else:
                                assert nodes == (4, 4) and p == excess == 0
        assert bool(options) == (k == 18)
        print("Weight", k, "relaxed integer patterns:", len(options))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without optimization so assertions run")
    small_weights()
    padding_check()
    assert comb(47, 11) == 17417133617
    assert 1 + 47**2 == 2210
    print("Cycle-test upper bound: 2210. Eleven-subsets:", comb(47, 11))
