"""Finite checks of the width reduction and the small phases. Standard library only."""
import cmath
import itertools
from fractions import Fraction as Q
from math import factorial, pi
from random import Random


def split(x, y, B, h):
    # All numerators expressed with common denominator 2**B.
    strip, tail = 0, 0
    for shift in range(0, B, h):
        xi = (x >> shift) % (1 << h)
        d = B - shift
        if d <= 2 * h:
            short_y = (y << (2 * h - d)) % (1 << (2 * h))
        else:
            m = d - 2 * h
            short_y = (y >> m) % (1 << (2 * h))
            tail += xi * (y % (1 << m)) << (B - h - h - m)
        strip += xi * short_y << (B - 2 * h)
    assert (strip + tail - x * y) % (1 << B) == 0


def multiply(x, y):
    p = [0j] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            p[i + j] += a * b
    return p


def check_polynomial():
    # Use a deliberately large angle, low degree and visible coefficient rounding.
    theta, D = pi / 8, 3
    L = [
        (1j**j) * round(theta**j / factorial(j) * 2**9) / 2**10
        for j in range(D)
    ]
    H = [-4 * u for u in multiply(multiply(L, L), [v.conjugate() for v in L])]
    for j in range(D):
        H[j] += 3 * L[j]

    def delta(j):
        if j < 3 * D:
            return (1j * theta) ** j / factorial(j) - (H[j] if j < len(H) else 0)
        q, r = divmod(j, D)
        c = 1j**j * (theta**D) ** q * theta**r / factorial(r)
        for k in range(1, q + 1):
            for l in range(1, D + 1):
                c /= r + (k - 1) * D + l
        assert abs(c / (1j * theta) ** j * factorial(j) - 1) < 1e-12
        return c

    def product_terms(z, limit):
        # Polynomial indexed by the total count in Appendix G.
        a = [1]
        for x in z:
            local = [sum(u * x**j for j, u in enumerate(H))] + [0j] * limit
            assert abs(local[0]) <= 1 + 1e-12
            for j in range((limit + 1) * D):
                cost = 1 if j < 3 * D else j // D
                local[cost] += delta(j) * x**j
            a = multiply(a, local)[: limit + 1]
        return sum(a)

    err = [0] * 4
    for z in itertools.product([0, 0.125, 0.5, 0.75, 0.9375], repeat=4):
        ideal = cmath.exp(1j * theta * sum(z))
        for i, k in enumerate([1, 2, 4, 8]):
            x = product_terms(z, k) / 2
            err[i] = max(err[i], abs(3 * x - 4 * abs(x) ** 2 * x - ideal))
    print("Max amplified block errors for count limits 1, 2, 4, 8:", err)
    assert err[-1] < 2e-13


def test_reciprocals():
    for d in range(1, 256):
        a, b = divmod(1 << 14, d)
        v = Q(a, 1 << 14) * sum(Q(b, 1 << 14) ** i for i in range(5))
        assert v == (1 - Q(b, 1 << 14) ** 5) / d
    # The long count tests must accept precisely the conjugate partition.
    for q in itertools.combinations_with_replacement(range(1, 5), 4):
        correct = tuple(sum(i >= j for i in q) for j in range(1, 5))
        accepted = []
        for m in itertools.combinations_with_replacement(range(5), 4):
            m = m[::-1]
            if sum(q) == sum(m) and all(
                m[j - 1] >= i for i, j in enumerate(q[::-1], 1)
            ):
                accepted.append(m)
        assert accepted == [correct]


if __name__ == "__main__":
    total = 0
    for B in range(2, 9):
        for h in range(1, B // 2 + 1):
            for x, y in itertools.product(range(1 << B), repeat=2):
                split(x, y, B, h)
                total += 1
    rng = Random(20261214)
    for _ in range(1000):
        B = rng.randrange(9, 2049)
        h = rng.randrange(1, B // 2 + 1)
        split(rng.getrandbits(B), rng.getrandbits(B), B, h)
    print("Exact rational phase splits checked:", total, "exhaustive and 1000 larger")
    check_polynomial()
    test_reciprocals()
    print("All checks passed.")
