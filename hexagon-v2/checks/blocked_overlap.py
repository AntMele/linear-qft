"""Exact integer checks for unequal words in the archived short draft, Sections III and V.

The phase identity and permutations work for any positive overlap width.
For small widths, use every input, offset and output, even outside the
prepared superposition. Larger widths use deterministic samples.
"""
from itertools import product
from math import prod
from random import Random


def suffix(maps):
    """Apply each suffix of a list of one-bit functions to zero."""
    def compose(f, g):
        return f[g[0]], f[g[1]]
    def tree(fs):
        if len(fs) <= 1:
            return fs
        n = len(fs)//2
        tail = tree(fs[n:])
        return [compose(t, tail[0]) for t in tree(fs[:n])] + tail
    return [t[0] for t in tree(maps)]+[0]


def add(x, y, bits, q):
    """Check that the carries can be cleared using only the result and y."""
    m = 1 << q
    a = [(x >> j) % m for j in range(0, bits, q)]
    b = [(y >> j) % m for j in range(0, bits, q)]
    def scan(u, subtract):
        fs = [tuple(int(r < s+c if subtract else r+s+c >= m)
                    for c in (0, 1)) for r, s in zip(u, b)]
        return suffix(fs[::-1])[::-1]
    cin = scan(a, False)
    out = [(r+s+c) % m for r, s, c in zip(a, b, cin)]
    assert cin == scan(out, True)
    z = sum(t << (j*q) for j, t in enumerate(out))
    assert z == (x+y) % (1 << bits)
    return z


def check(widths, q, sample=0):
    m = 1 << q
    rad = [1 << a for a in widths]
    size = prod(rad)
    dims = [r*m for r in rad[:-1]] + [rad[-1]]
    tails = [prod(rad[i+1:]) for i in range(len(rad))]
    places = [prod(rad[:i]) for i in range(len(rad))]
    denominator = size*m
    rng = Random(25)
    def cases(dimensions):
        if sample:
            return (tuple(rng.randrange(d) for d in dimensions) for _ in range(sample))
        return product(*(range(d) for d in dimensions))

    rows = []
    failed_unsigned = 0
    for raw in cases(dims):
        w = [z % r for z, r in zip(raw, rad)]
        k = [(z//r+m//2) % m-m//2 for z, r in zip(raw[:-1], rad)]
        z = [wi+ki*r for wi, ki, r in zip(w, k, rad)]+[w[-1]]
        digits = sum(wi*j for wi, j in zip(w, places))
        unsigned = sum((ki % m)*j for ki, j in zip(k, places[1:]))
        signs = sum((ki < 0)*m*j for ki, j in zip(k, places[1:]))
        n = sum(widths)
        y = add(add(digits, unsigned, n, q), -signs, n, q)
        assert y == sum(zi*j for zi, j in zip(z, places)) % size
        failed_unsigned += int((digits+unsigned) % size != y)
        rows.append((y, k, w, z))
    if not sample:
        assert len({(y, tuple(k)) for y, k, *_ in rows}) == prod(dims)
    if sum(widths[1:]) > q:
        assert failed_unsigned > 0

    inputs = set()
    count = 0
    for j, data in enumerate(cases([size]+[m]*(len(widths)-1))):
        x, d = data[0], data[1:]
        words = [(x//t) % r for r, t in zip(rad, tails)]
        v = [u*m//r for u, r in zip(words[1:], rad[1:])]
        s = [add(u*m+di, vi, a+q, q)
             for u, di, vi, a in zip(words, d, v, widths)]+[words[-1]]
        high = [u//m for u in s[:-1]]+[s[-1]]
        maps = [tuple(int(u % m < ((h-c) % r)*m//r) for c in (0, 1))
                for u, h, r in zip(s, high[1:], rad[1:])]
        cs = suffix(maps)
        recovered = [(h-c) % r for h, c, r in zip(high, cs, rad)]
        assert recovered == words
        assert tuple((u-vi) % m for u, vi in zip(s, v)) == d
        inputs.add(tuple(s))
        for y, k, w, z in ([rows[j]] if sample else rows):
            target = x*y*m + size*sum(di*ki for di, ki in zip(d, k))
            local = sum(si*zi*(denominator//l) for si, zi, l in zip(s, z, dims))
            residual = 0
            for i, di in enumerate(d):
                tail = tails[i]
                beta_num = (x*m) % tail
                residual += w[i]*(beta_num-di*tail)*(size//(rad[i]*tail))
                residual += k[i]*beta_num*(size//tail)
            assert (local+residual-target) % denominator == 0
            count += 1
    if not sample:
        assert len(inputs) == prod(dims)
    print(widths, 'overlap', q, 'checked', count, 'matrix entries')
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    count = sum(check(*spec) for spec in [
        ((2, 1, 1), 1), ((1, 2, 1), 1), ((2, 2, 1), 1), ((4, 2), 2),
        ((4, 4, 2), 2, 1500), ((8, 24, 16, 8), 8, 1500),
        ((48, 48, 48, 16), 16, 1500), ((16,), 8, 100)])
    print('Checks passed for', count, 'entries, including signed sums and inverse carries.')
