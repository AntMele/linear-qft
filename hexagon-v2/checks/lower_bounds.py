"""Exact four-qubit witness, precision tests and two-qubit influence bounds."""
from collections import Counter
from fractions import Fraction


PAIRS = (("IZZX", "XIZZ"), ("ZZXZ", "IXIZ"), ("IZYY", "XZIX"),
         ("IYIZ", "XXIZ"), ("XIZI", "XIXI"), ("XIXZ", "XZXX"),
         ("YIXZ", "XYIZ"), ("YXXI", "YYXI"))


def graph_sign(x):
    a, b, c, d = ((x >> j) & 1 for j in range(4))
    return (-1) ** (c * b + d * a + d * b)


def add_root(coeffs, sign, power):
    # z = exp(i pi / 8) and z^8 = -1.
    h, k = divmod(power, 8)
    coeffs[k] += sign * (-1 if h % 2 else 1)


def pauli(a, b):
    return "".join("IXZY"[((a >> k) & 1) + 2 * ((b >> k) & 1)]
                   for k in range(3, -1, -1))


def scaled_expectation(a, b):
    """256 times the expectation of the Hermitian Pauli i^(a.b) X^a Z^b."""
    coeffs = [0] * 8
    phase = 4 * (a & b).bit_count()
    for y in range(16):
        ysign = (-1) ** (y & b).bit_count()
        for x in range(16):
            for w in range(16):
                add_root(coeffs, ysign * graph_sign(x) * graph_sign(w),
                         phase + x * y - w * (y ^ a))
    assert coeffs[4] == 0
    assert all(coeffs[j] == -coeffs[8 - j] for j in (1, 2, 3))
    # c0+c2 sqrt(2)+(c1-c3+c3 sqrt(2)) sqrt(2+sqrt(2)).
    return coeffs[0], coeffs[2], coeffs[1] - coeffs[3], coeffs[3]


def sign(x):
    return (x > 0) - (x < 0)


def sign_quadratic(a, b):
    if a * b >= 0:
        return sign(a + b)
    return sign(a) * sign(a*a - 2*b*b)


def sign_real(a, b, c, d):
    """Exact sign by comparing squares of opposite-sign summands."""
    left = sign_quadratic(a, b)
    right = sign_quadratic(c, d)
    if left * right >= 0:
        return sign(left + right)
    x, y = c*c + 2*d*d, 2*c*d
    return left * sign_quadratic(a*a + 2*b*b - 2*x - 2*y,
                                  2*a*b - x - 2*y)


def test_witness():
    heavy = {}
    values = Counter()
    for a in range(16):
        for b in range(16):
            signed = scaled_expectation(a, b)
            absolute = tuple(x * sign_real(*signed) for x in signed)
            values[absolute] += 1
            x, y, z, w = absolute
            if a == b == 0:
                assert absolute == (256, 0, 0, 0)
                continue
            assert sign_real(x - 128, y, z, w) <= 0
            if sign_real(x - 96, y, z, w) > 0:
                heavy[pauli(a, b)] = a, b
    assert len(heavy) == 16 and set(heavy) == {s for pair in PAIRS for s in pair}
    for p, q in PAIRS:
        a, b = heavy[p]
        c, d = heavy[q]
        assert ((a & d) ^ (b & c)).bit_count() % 2
    pair_count = len(PAIRS)
    assert 8 + pair_count*4 + (15 - pair_count)*3 == 61 < 64
    large = {v: n for v, n in values.items() if sign_real(v[0]-96, *v[1:]) > 0}
    # sqrt(4 - 2 sqrt(2)) = (2 - sqrt(2)) sqrt(2 + sqrt(2)).
    assert large == {(256, 0, 0, 0): 1, (128, 0, 0, 0): 6,
                     (0, 64, 64, -32): 8, (64, 32, 0, 0): 2}
    print("All 256 Pauli coefficients verified exactly. Eight anticommuting pairs.")
    print("Large absolute values, scaled by 256:", large)


def test_precision():
    # For all odd x, conjugation if needed and a multiple of pi/2 suffice.
    for x in range(1, 16, 2):
        assert any((s*x + 4*j) % 16 == 1 for s in (-1, 1) for j in range(4))
    for marks in range(4, 150):
        for t in range(150):
            for n in range(4, marks + 1):
                k = min(t, marks - n + 1)
                assert 2*k <= marks + t - n + 1
    print("All odd residues and small interval counts checked.")


def test_influence():
    # F_N applied twice negates the label. Every low/high pair must
    # distinguish these three targets, with the low bit read first.
    for n in range(4, 257):
        m = n // 2
        mask = (1 << n) - 1
        low = (1 << m) - 1
        high = mask ^ low
        for x, lo, hi in [(0, 0, 0), (1, 1, 1), (1 << m, 0, 1)]:
            output = (-x) & mask
            assert output & low == lo * low and output & high == hi * high
        kept = set()
        for a in (0, m):
            kept.update(range(a + 1, min(a + 6, n) + 1))
            missed = sum(Fraction(1, 1 << (j - a)) for j in range(a + 7, n + 1))
            assert missed <= Fraction(1, 64)
        assert len(kept) <= 12
    # Use pi < 22/7 and the infinite geometric tail.
    distance = 2 * Fraction(22, 7) / 64
    assert distance < Fraction(1, 6)
    assert 3 * (Fraction(1, 2) - distance) > 1
    print("Three-input influence test passed for n from 4 through 256.")


if __name__ == "__main__":
    test_witness()
    test_precision()
    test_influence()
