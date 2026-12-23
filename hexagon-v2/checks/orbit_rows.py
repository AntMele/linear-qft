"""Small, reproducible checks for the orbit and boundary calculations in the unified QFT appendix.

These tests check algebraic identities on finite examples. They do not prove
expansion of the cited graph family, gate counts or the asymptotic error bounds.
Run from the unitary-gate-proof directory with python3 -B checks/orbit_rows.py.
"""

from itertools import product
from random import Random

import numpy as np


def multiply(x, y, modulus):
    """Multiply quaternions 1+xi+yj+zk modulo odd scalar units."""
    a, b, c = x
    d, e, f = y
    inv = pow((1 - a*d - b*e - c*f) % modulus, -1, modulus)
    return tuple((inv * z) % modulus for z in (
        a+d+b*f-c*e, b+e+c*d-a*f, c+f+a*e-b*d))


def orbit_checks():
    identity = (0, 0, 0)
    generator = (4, 0, 0)
    for bits in range(3, 80):
        q = 1 << bits
        power = generator
        for j in range(bits-2):
            assert power != identity
            assert power[0] % (1 << (j+3)) == 1 << (j+2)
            power = multiply(power, power, q)
        assert power == identity

    rng = Random(831)
    edges = 0
    moved = 0
    for bits in range(3, 7):
        q = 1 << bits
        group = [a for a in product(range(0, q, 2), repeat=3)
                 if (1 + sum(z*z for z in a)) % 8 == 1]
        assert len(group) == 1 << (3*bits-4)
        other = rng.sample(group, min(5, len(group)))
        for shift in range(1, bits-1):
            order = 1 << shift
            gen = generator
            for _ in range(bits-2-shift):
                gen = multiply(gen, gen, q)
            where, rows = {}, []
            for root in group:
                if root in where:
                    continue
                x, row = root, []
                for i in range(order):
                    assert x not in where
                    where[x] = len(rows), i
                    row.append(x)
                    x = multiply(gen, x, q)
                assert x == root
                rows.append(row)
            assert len(where) == len(group)
            for row in rows:
                for v in other:
                    ri, offset = where[multiply(row[0], v, q)]
                    for i, point in enumerate(row):
                        target = multiply(point, v, q)
                        assert target == rows[ri][(i+offset) % order]
                        moved += int(target != rows[ri][(i-offset) % order])
                        edges += 1
    assert moved > 0
    print(f"Order checks passed for 77 moduli, orbit shifts on {edges} edges, "
          f"{moved} caught a reversed shift.")


def apply_axes(a, x):
    return np.einsum("ui,vj,wk,ijk->uvw", a, a, a, x, optimize=True)


def boundary_checks():
    rng = np.random.default_rng(591)
    wrong = 0
    trials = 0
    for side in range(2, 6):
        for _ in range(40):
            a = rng.integers(0, 16, size=(side+1, side))
            b = rng.integers(0, 2**15, size=(side,)*3)
            repeats = rng.integers(0, 2, size=(4,)+(side+1,)*3)
            counts = repeats.sum(axis=0)
            forward = int((repeats * apply_axes(a, b)).sum())
            transpose = int((b * apply_axes(a.T, counts)).sum())
            assert forward == transpose
            wrong += int(transpose != int((b * apply_axes(a.T, counts.swapaxes(1,2))).sum()))
            trials += 1
    assert wrong > 0

    # For exact integer grids, test the propagation of the fraction of large
    # entries without assuming the continuous net argument at small sizes.
    side, mod = 2, 5
    a = np.array(list(product(range(mod), repeat=side)))
    vectors = np.array(list(product(range(mod), repeat=side)))
    live = np.any(vectors != 0, axis=1)
    guaranteed = np.min(np.count_nonzero((vectors @ a.T)[live] % mod, axis=1))
    for _ in range(48):
        x = rng.integers(0, mod, size=(side,)*3)
        if x.any():
            assert np.count_nonzero(apply_axes(a,x) % mod) >= guaranteed**3
    print(f"Boundary transposes passed on {trials} cubes, {wrong} caught swapped axes. "
          "The 3-axis density check passed.")


def size_checks():
    for t in range(1, 200):
        # s = 2^(10t), r = s^(3/10), K = r^3*4^j. Use l_0 = 1
        # only to test the powers of s, ignoring the fixed graph constant.
        s = 1 << (10*t)
        r = 1 << (3*t)
        j = (t+1)//2
        k = r**3 * 4**j
        assert s <= k < 4*s
        assert k*(1 << (2*t)) <= 4**(12*j)
        assert (k//r)**4 * (1 << (2*t)) <= 4**4 * s**3
    print("Base length, recursion decrease and dense-work exponents passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    orbit_checks()
    boundary_checks()
    size_checks()
