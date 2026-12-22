"""Check the four-qubit test in Appendix O using integer arithmetic only."""

from collections import Counter


# Real and imaginary parts, in computational-basis order.
W = (
    (4, 0), (5, 3), (-3, 3), (0, 2), (4, 0), (-6, 2), (3, 3), (1, 3),
    (4, 0), (1, -3), (3, -3), (-6, -2), (4, 0), (0, -2), (-3, -3), (5, -3),
)


def sign(x):
    """The coefficient of |x> in 4|u> for the three controlled-Z gates."""
    a, b, c, d = ((x >> j) & 1 for j in range(4))
    return (-1) ** (c * b + d * a + d * b)


def pauli_value(p, q):
    """Compute |<w|X^p Z^q|w>|. A Pauli's global phase drops out."""
    real = imag = 0
    for x, (a, b) in enumerate(W):
        c, d = W[x ^ p]
        s = (-1) ** (x & q).bit_count()
        real += s * (a * c + b * d)
        imag += s * (b * c - a * d)
    assert real == 0 or imag == 0
    return abs(real) + abs(imag)


def fourier_coefficients():
    """Reduce 16<w|F_16|u> modulo z^8 + 1 for z = exp(i pi/8)."""
    coeff = [0] * 8
    for y, (a, b) in enumerate(W):
        for x in range(16):
            # Complex conjugation gives a - b*z^4.
            for power, value in ((x * y, a), (x * y + 4, -b)):
                j, r = divmod(power, 8)
                coeff[r] += (-1) ** j * sign(x) * value
    return coeff


def main():
    assert sum(a*a + b*b for a, b in W) == 312
    values = [pauli_value(p, q) for p in range(16) for q in range(16)]
    assert Counter(v for v in values if v > 120) == {312: 1, 176: 2, 168: 2, 136: 4}
    excess = sum(max(v - 120, 0) for v in values)
    assert excess == 464
    assert 16 * 120 + excess == sum(sorted(values)[-16:]) == 16 * 149

    # Pair z^j with -z^(8-j) to obtain the real cosine expansion.
    assert fourier_coefficients() == [64, 40, 96, 8, 0, -8, -96, -40]
    # Bounds in thousandths for sqrt(2), cos(pi/8) and sin(pi/8).
    assert 1414**2 < 2 * 1000**2 < 1415**2
    assert 4 * 923**2 < (2000 + 1414) * 1000
    assert 4 * 382**2 < (2000 - 1415) * 1000
    lower = 4000 + 5 * 923 + 6 * 1414 + 382
    assert 2 * lower**2 > 611 * 1000**2
    assert 611 - 312 - 2 * 149 == 1
    print("All 256 Pauli coefficients checked. Stabilizer bound 149, ideal value > 611/2.")


if __name__ == "__main__":
    main()
