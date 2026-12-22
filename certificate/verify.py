#!/usr/bin/env python3
"""Independent check of the certificate, directly from the definitions in Section 3 of the paper.

It does not use the Lean code.  All tests that decide are in exact integer arithmetic.  Needs NumPy.
  python3 verify.py            checks the list of 539 caps and all 20 cells (under a minute)
"""
import itertools, json, os, sys
from fractions import Fraction
from math import comb
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
D = 139991040
popcount = lambda x: bin(x).count('1')


def load():
    data = json.load(open(os.path.join(HERE, 'certificate.json')))
    return [int(h, 16) for h in data['caps']], [[int(x, 16) for x in r] for r in data['extensions']], data['cells']


# ---------------------------------------------------------------- the list of caps

def is_cap(H):
    P = [x for x in range(64) if H >> x & 1]
    return all(not H >> (x ^ y) & 1 for x in P for y in P)


def check_list(caps, extensions):
    """The empty set is listed, and a linear map carries every one-point extension of a listed cap to a listed cap."""
    assert 0 in caps and len(set(caps)) == 539 and all(map(is_cap, caps))
    count = 0
    for H, words in zip(caps, extensions):
        P = [x for x in range(64) if H >> x & 1]
        sums = {x ^ y for x in P for y in P}
        free = [p for p in range(1, 64) if p not in sums and p not in P]
        assert len(free) == len(words)
        for p, w in zip(free, words):
            target, w, pts = caps[w % 1024], w >> 10, P + [p]
            while w:
                a, b = divmod(w % 64 - 1, 6)
                assert a != b and a < 6
                pts = [x ^ (1 << b) if x >> a & 1 else x for x in pts]    # an invertible linear map
                w >>= 6
            assert sum(1 << x for x in pts) == target
            count += 1
    return count


# ---------------------------------------------------------------- the statistics of a cap

def subspaces():
    """Every 4-dimensional subspace of F_2^6 once: a basis in reduced echelon form and two coset representatives."""
    out = []
    for piv in itertools.combinations(range(6), 4):
        free = [i for i in range(6) if i not in piv]
        slots = [(r, f) for r in range(4) for f in free if f < piv[r]]
        for bits in itertools.product((0, 1), repeat=len(slots)):
            rows = [1 << p for p in piv]
            for (r, f), b in zip(slots, bits):
                rows[r] |= b << f
            out.append((rows, [1 << f for f in free]))
    return out


def tables():
    """For subsets A of F_2^4: the size, and the numbers #{a in A : a + u in A} for the 16 vectors u."""
    A = np.arange(1 << 16)
    bit = [(A >> x) & 1 for x in range(16)]
    corr = np.stack([sum(bit[x] * bit[x ^ u] for x in range(16)) for u in range(16)], axis=1)
    return sum(bit), corr


def statistics(caps):
    """Lists `types`, `flags` and integer arrays N1[t][i,j,h], N2[t][i,j,h]: the number of triples (X; {y, w}) with
    flags i <= j, and the same sum weighted by the size of the slice at y + w."""
    size, corr = tables()
    subs = subspaces()
    assert len(subs) == 651
    slices = np.zeros((len(caps), 651, 4), dtype=np.int64)
    member = np.array([[H >> x & 1 for x in range(64)] for H in caps])
    for n, (rows, (f, g)) in enumerate(subs):
        for j, c in enumerate((0, f, g, f ^ g)):
            for u in range(16):
                x = c
                for i in range(4):
                    if u >> i & 1:
                        x ^= rows[i]
                slices[:, n, j] += member[:, x] << u
    e = np.einsum('hnu,hnju->hnj', corr[slices[:, :, 0]], corr[slices])      # e(A_0, A_y)
    s = size[slices]
    types = sorted(set(e[:, :, 0].ravel().tolist()))
    flags, N1, N2 = [], [], []
    hh = np.broadcast_to(np.arange(len(caps))[:, None], e.shape[:2])
    for t in types:
        mask = e[:, :, 0] == t
        code = s * 10000 + e
        codes = sorted(set(code[mask][:, 1:].ravel().tolist()))
        flags.append([divmod(c, 10000) for c in codes])
        n = len(codes)
        ix = np.searchsorted(codes, code[mask])
        sz, h = s[mask], hh[mask]
        a = np.zeros((n, n, len(caps)), dtype=np.int64)
        b = np.zeros_like(a)
        for i, j, l in ((1, 2, 3), (1, 3, 2), (2, 3, 1)):
            lo, hi = np.minimum(ix[:, i], ix[:, j]), np.maximum(ix[:, i], ix[:, j])
            np.add.at(a, (lo, hi, h), 1)
            np.add.at(b, (lo, hi, h), sz[:, l])
        N1.append(a)
        N2.append(b)
    return types, flags, N1, N2


def zero_sum(H):
    """Numbers of zero-sum j-subsets of H for j = 0, ..., 7."""
    c = [[0] * 64 for _ in range(8)]
    c[0][0] = 1
    for v in range(64):
        if H >> v & 1:
            for j in range(7, 0, -1):
                c[j] = [x + c[j - 1][i ^ v] for i, x in enumerate(c[j])]
    return [c[j][0] for j in range(8)]


# ---------------------------------------------------------------- the certificates

def polynomial_ok(cell, m):
    """u + v p + 63 p (y0 + y1 p) + 8000 D d^2 (2d - 1/8) sum m_s d^s >= 0 for pa <= p <= pb, d = p/1000."""
    pa, w = Fraction(cell['pa']), cell['pb'] - cell['pa']
    c = [Fraction(0)] * 8
    c[0] += cell['u']
    c[1] += cell['v'] + 63 * cell['y0']
    c[2] += 63 * cell['y1']
    for s in range(5):
        c[s + 3] += Fraction(16000 * D * m[s], 1000 ** (s + 3))
        c[s + 2] -= Fraction(1000 * D * m[s], 1000 ** (s + 2))
    t = [sum(c[k] * comb(k, i) * pa ** (k - i) * w ** i for k in range(i, 8)) for i in range(8)]
    return all(sum(Fraction(comb(i, k), comb(7, k)) * t[k] for k in range(i + 1)) >= 0 for i in range(8))


def check_cell(cell, N1, N2, size, Z):
    gram = lambda L: (lambda A: A.dot(A.T))(np.array(L, dtype=object))
    M = gram(cell['LM'])
    m = [sum(M[i, s - i] for i in range(3) if 0 <= s - i < 3) for s in range(5)]
    assert polynomial_ok(cell, m)
    q = [2222080 * size, 0 * size, 14336 * Z[:, 4], 1280 * Z[:, 5], 160 * Z[:, 6], 35 * Z[:, 7]]
    worst = []
    for p in (cell['pa'], cell['pb']):
        val = 1000 * size * (cell['y0'] + cell['y1'] * p) + cell['u'] + cell['v'] * p
        for s in range(5):
            val = val + m[s] * (8000 * q[s + 1] + (8 * p - 1000) * q[s])
        for a, b, LF, LL in zip(N1, N2, cell['LF'], cell['LL']):
            F, G = gram(LF), gram(LL)
            g = np.diag(G)
            W = 1000 * F + (2000 - 32 * p) * G + (8 * p - 1000) * (g[:, None] + g[None, :])
            i, j = np.nonzero(a.any(axis=2))
            val = val + W[i, j].dot(a[i, j].astype(object)) + 1000 * G[i, j].dot(b[i, j].astype(object))
        worst.append(max(val))
    return max(worst) < 0


def main():
    caps, extensions, cells = load()
    print('caps:', len(caps), ' one-point extensions:', check_list(caps, extensions), ' list complete: OK')
    types, flags, N1, N2 = statistics(caps)
    print('types:', len(types), ' flags per type:', [len(f) for f in flags])
    size = np.array([popcount(H) for H in caps], dtype=object)
    Z = np.array([zero_sum(H) for H in caps], dtype=object)
    assert cells[0]['pa'] == 152 and cells[-1]['pb'] == 300 and all(x['pb'] == y['pa'] for x, y in zip(cells, cells[1:]))
    ok = True
    for c in cells:
        good = check_cell(c, N1, N2, size, Z)
        ok &= good
        print(f"density {c['pa']/1000:.3f} - {c['pb']/1000:.3f}:", 'OK' if good else 'FAILED')
    print('ALL OK' if ok else 'FAILED')
    sys.exit(not ok)


if __name__ == '__main__':
    main()
