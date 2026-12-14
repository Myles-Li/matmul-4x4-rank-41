"""Exact arithmetic for Section 81.5, conditional on the stated normal form."""
from fractions import Fraction
from itertools import combinations, product


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def det(rows):
    """Fraction-free elimination, including row swaps."""
    a = [list(x) for x in rows]
    n = len(a)
    sign = divisor = 1
    for k in range(n-1):
        if not a[k][k]:
            r = next((r for r in range(k+1, n) if a[r][k]), None)
            if r is None:
                return 0
            sign = -sign
            a[k], a[r] = a[r], a[k]
        u = a[k]
        for v in a[k+1:]:
            x = v[k]
            for j in range(k+1, n):
                value = v[j]*u[k] - x*u[j]
                v[j], rem = divmod(value, divisor)
                assert not rem
        divisor = u[k]
    return sign*a[-1][-1]


def unit(i, n=7):
    return tuple(int(i == j) for j in range(n))


def array(last):
    a, b, c, d = (unit(i, 4) for i in range(4))
    return [a, b, (1,1,0,0), c, d, (0,0,1,1), (1,0,1,0), (0,1,0,1), last]


def dual(points, ids, forms):
    rows = [points[i] for i in ids]
    denom = det(rows)
    assert denom
    forms.append(denom)
    # Row i of the point array paired with column j of its inverse.
    out = {}
    for i, index in enumerate(ids):
        out[index] = tuple(Fraction(det(rows[:i] + [unit(k,4)] + rows[i+1:]), denom)
                           for k in range(4))
        assert [dot(x, out[index]) for x in rows] == list(unit(i,4))
    return out


def tensor(t):
    v0 = [(1,0), (0,1), (-1,-1)]
    q0 = [(-y,x) for x,y in v0]
    def grid(g):
        return [tuple(a*b for a in x for b in y) for x in g for y in g]
    v, q = grid(v0), grid(q0)
    u = array((1,t,-t,-1))
    w = array((t,1,-1,-t))
    A = C = [1,2,3,6,7,9,11]
    B = [0,1,2,4,5,8,10]
    data = [t*int(a//4 == c%4 and a%4 == b//4 and b%4 == c//4)
            for a,b,c in product(A,B,C)]
    forms = []
    near = [[j for j in range(9) if dot(v[i], q[j])] for i in range(9)]
    assert all(len(js) == 4 for js in near)
    p = [dual(u, js, forms) for js in near]
    r = [dual(w, js, forms) for js in near]
    for i in range(9):
        for j in near[i]:
            assert i in near[j]
            x = [p[j][i][a//4]*q[j][a%4]/dot(v[i],q[j]) for a in A]
            y = [v[i][b//4]*r[i][j][b%4] for b in B]
            z = [w[j][c//4]*u[i][c%4] for c in C]
            for k, (l,m,n) in enumerate(product(x,y,z)):
                if l and m and n:
                    data[k] -= t*l*m*n
    return data, forms


def coefficients():
    samples = [tensor(t) for t in range(2,15)]
    # Only one row can vary in each of the local determinants.
    for d in zip(*(x[1] for x in samples), strict=True):
        a = d[1]-d[0]
        b = d[0]-2*a
        assert not a or b in (0,a,-a)
        assert all(a*t+b == n for t,n in enumerate(d,2))
    # Each adjugate entry is affine. Clearing [t(t-1)(t+1)]^2 gives
    # degree at most 1+2+2+6 = 11 in the difference with a quadratic.
    result = []
    for values in zip(*(x[0] for x in samples), strict=True):
        a = Fraction(values[2] - 2*values[1] + values[0], 2)
        b = values[1]-values[0]-5*a
        c = values[0]-4*a-2*b
        assert all(a*t*t+b*t+c == n for t,n in enumerate(values,2))
        assert all(x.denominator == 1 for x in (a,b,c))
        result.append((int(c),int(b),int(a)))
    assert sum(any(p) for p in result) == 53
    return result


def minor(polys, t):
    g = [a+t*b+t*t*c for a,b,c in polys]
    coords = range(7)
    projection = [(1,0,0,0,0,-1,0), (0,1,0,0,1,-1,0), (0,0,1,0,1,-1,0),
                  (0,0,0,1,-1,0,0), (0,0,0,0,1,-1,1)]
    projected = [[dot(p,g[k:k+7]) for k in range(0,343,7)] for p in projection]
    source = list(product(combinations(range(5),2), coords))
    target = list(product(combinations(range(5),3), coords))
    rows = []
    for v,(J,j) in enumerate(target):
        if v in (29,44,61,66):
            continue
        row = []
        for u,(I,i) in enumerate(source):
            if u in (21,36,67,69):
                continue
            diff = set(J)-set(I)
            if len(diff) == 1:
                r = diff.pop()
                row.append((-1)**sum(a < r for a in I) * projected[r][7*i+j])
            else:
                row.append(0)
        rows.append(row)
    assert len(rows) == 66 and all(len(row)==66 for row in rows)
    return det(rows)


def planes(t):
    e = [unit(i) for i in range(7)]
    def vec(i,j,a=1,b=1):
        return tuple(a*x+b*y for x,y in zip(e[i],e[j],strict=True))
    return [
        (0, (e[5], e[0]),                            2, (e[5], e[6])),
        (1, (e[3], e[1]),                            1, (e[3], e[4])),
        (4, (vec(2,5,1,-1), vec(4,5,1,t+1)),        3, (vec(2,5,1,-1), vec(1,2,t,t+1))),
        (6, (vec(2,3,1,-1), vec(6,3,1,1-t)),        5, (vec(2,3,1,-1), vec(0,2,t,t-1))),
    ]


def slice_rows(polys, t):
    g = [a+t*b+t*t*c for a,b,c in polys]
    rows = {}
    for i,(a,left,b,right) in enumerate(planes(t)):
        for side,plane in enumerate((left,right)):
            inds = [7*a+j if not side else 7*j+b for j in range(7)]
            rows[i,side] = plane, [g[7*r:7*r+7] for r in inds]
    return rows


def nonzero_minor(samples, size, bound):
    # Seek one minor with no roots away from 0, 1, -1.
    assert len(samples) == bound+1
    powers = [tuple(t**i * (t-1)**j * (t+1)**k for t in range(2,3+bound))
              for i,j,k in product(range(bound+1), repeat=3) if i+j+k <= bound]
    for ii in combinations(range(len(samples[0])), size):
        for jj in combinations(range(7), size):
            values = [det([[a[i][j] for j in jj] for i in ii]) for a in samples]
            if not values[0]:
                continue
            if any(all(x*vals[0] == y*values[0] for x,y in zip(values,vals,strict=True))
                   for vals in powers):
                return
    raise AssertionError("No suitable nonvanishing minor")


def check_planes(polys):
    # Degree at most four suffices for every minor below.
    rows = [slice_rows(polys,t) for t in range(2,7)]
    for key in rows[0]:
        nonzero_minor([r[key][0] for r in rows],2,4)
        nonzero_minor([r[key][1] for r in rows],2,4)
        for r in rows:
            (p,q), points = r[key]
            for v in points:
                for cols in combinations(range(7),3):
                    assert det([[w[j] for j in cols] for w in (p,q,v)]) == 0, (key,cols,v)
    for first,second in combinations(rows[0],2):
        both = [r[first][0]+r[second][0] for r in rows]
        if first[0] != second[0]:
            nonzero_minor(both,4,4)
        else:
            nonzero_minor(both,3,4)
            for m in both:
                for cols in combinations(range(7),4):
                    assert det([[v[j] for j in cols] for v in m]) == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization to enable checks.")
    polys = coefficients()
    check_planes(polys)
    for t in range(-66, 67):
        assert minor(polys, t) == t**56 * (t-1)**8 * (t+1)**12, t
    print("Section 81: 53 entries, 133 determinant values and the eight slice planes checked.")
