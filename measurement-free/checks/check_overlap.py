"""Finite algebra tests for the high-half projection and its normalization.

Run with Python 3 and NumPy. The dense tests use all input columns. The
geometric-series tests deliberately use small substitutes for P**2 to exercise
both types of bins. The final integer tests use the asymptotic parameters.
These checks do not construct the full gate list or prove asymptotic bounds.
"""
import os

for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[variable] = "1"

from fractions import Fraction
from math import comb, isqrt
import numpy as np


def phase(turns):
    return np.exp(2j * np.pi * turns)


def log2_exact(n):
    assert n > 0 and not (n & (n - 1))
    return n.bit_length() - 1


def pow2ceil(n):
    return 1 << (n - 1).bit_length()


def kernel_direct(m, t):
    return phase(t[..., None] * (np.arange(m) / m)).mean(axis=-1)


def defect(m):
    """Direct shortest-residue law, compared with literal high-half tests."""
    l = isqrt(m)
    assert l * l == m
    j = np.arange(-m // 2, m // 2)
    c = np.arange(l) / l
    prob = abs(kernel_direct(m, c[None, :] - j[:, None])) ** 2
    assert np.max(abs(prob.sum(axis=0) - 1)) < 1e-12
    u = np.arange(m)
    same = ((u + j[:, None]) % m) // l == u // l
    keep = same.mean(axis=1)
    assert np.array_equal(keep, np.maximum(0, 1 - abs(j) / l))
    return np.dot(1 - keep, prob.mean(axis=1))


def dense(m, r, project=True):
    """Compare the circuit trace with the factorization, in column batches."""
    l, n = isqrt(m), m**r
    words = (m,) * r
    a = np.arange(m)
    f = phase(np.outer(a, a) / m) / np.sqrt(m)
    # B_i = F_i^dagger C_i F_i, with every C_i reading just the high half.
    b = np.stack([f.conj().T @ (phase(a * (z // l) / (m * l))[:, None] * f) for z in a])
    # Zero block from writing the high bits before B_i and undoing them
    # using the word after B_i. Only the XOR zero outcome contributes.
    gram = np.bitwise_xor.outer(a // l, a // l) == 0
    labels = np.stack(np.unravel_index(np.arange(n), words), axis=1)
    value = 0j
    retained_mass = 0.0
    for start in range(0, n, 128):
        x = labels[start : start + 128]
        width = len(x)
        arr = np.zeros((n, width), dtype=complex)
        arr[start + np.arange(width), np.arange(width)] = 1
        arr = arr.reshape(words + (width,))
        for parity in (0, 1):
            for i in range(parity, r - 1, 2):
                op = b * gram if project and parity == 0 and i >= 2 else b
                state = np.moveaxis(arr, (i + 1, i), (0, 1))
                result = op @ state.reshape(m, m, -1)
                arr = np.moveaxis(result.reshape(state.shape), (0, 1), (i + 1, i))
        if project:
            # Check the stronger entrywise identity, before taking the trace.
            # Compare each input column before the common final transforms.
            ref = (labels[:, -1, None] == x[None, :, -1]).astype(complex)
            for i in range(r - 1):
                ref *= b[x[None, :, i + 1], labels[:, i, None], x[None, :, i]]
                if i >= 2 and i % 2 == 0:
                    ref *= gram[labels[:, i, None], x[None, :, i]]
            assert np.max(abs(arr.reshape(n, width) - ref)) < 2e-13
            retained_mass += np.sum(abs(ref) ** 2)
        for i in range(r):
            arr = np.moveaxis(np.tensordot(f, arr, axes=(1, i)), 0, i)
        # Both circuit and reference omit the same final output permutation.
        turns = labels @ x.T / m + labels[:, :-1] @ (x[:, 1:] // l).T / (m * l)
        v = phase(turns) / np.sqrt(n)
        value += np.sum(v.conj() * arr.reshape(n, width))
    if project:
        assert abs(value - retained_mass) < 2e-12 * n
    return value / n


def predicate(q, r):
    """Compare the bitwise rule against the explicitly retained interactions."""
    p = q * r
    for i in range(p):
        for j in range(p):
            gap = (p - 1 - j) // q - i // q
            omitted = gap >= 2 or (gap == 1 and j % q < q // 2)
            exponent = p - i - j
            actual = i % q + exponent - 1 >= 3 * q // 2
            assert actual == omitted
            if actual:
                assert exponent >= q // 2 + 2


def expansion(m, cutoff, order):
    """Return coefficients by total geometric length, before the inverse."""
    l = isqrt(m)
    q = log2_exact(m)
    z = np.arange(l)
    result = np.zeros(order + 1)
    worst_kernel = 0.0
    seen = []
    for d in range(q):
        D = 1 << d
        J = D + np.arange(D)
        H = min(m, m * cutoff // D)
        # The conditional success test h<J is used only below L.
        test = (
            (np.arange(2 * D)[None, :] < J[:, None]).mean(axis=1)
            if D < l
            else np.ones(D)
        )
        for sign in (-1, 1):
            j = J * sign
            valid = (j >= -m // 2) & (j < m // 2)
            if not np.any(valid):
                continue
            seen.extend(j[valid])
            # A D_{2q} phase with this first argument gives zeta^h.
            arg = ((-j[:, None]) % m) * m + z[None, :] * (m // l)
            t = z[None, :] / l - j[:, None]
            powers = phase((arg[..., None] * np.arange(H) % (m * m)) / (m * m))
            direct = kernel_direct(m, t)
            scale = D * min(1.0, 2 * D / l)
            if D <= cutoff:
                # Direct bins have no geometric repetitions.
                base = powers.mean(axis=-1)
                ratio = np.zeros_like(base)
            else:
                ratio = powers.mean(axis=-1)
                assert np.max(abs(ratio[valid])) <= 1 / cutoff + 1e-12
                # Fix h. Of the H possible choices of b, H-1-h obey h<b.
                triangular = (powers * (H - 1 - np.arange(H))).sum(axis=-1) / H**2
                fair = (1 - phase((arg % m) / m)) / 2
                base = triangular * fair
                scale *= 4 * (H / m) ** 2
            assert scale <= 8 * cutoff**2 / l
            recovered = base * (2 * H / m if D > cutoff else 1) / (1 - ratio)
            worst_kernel = max(
                worst_kernel, np.max(abs(recovered[valid] - direct[valid]))
            )
            weights = scale * (test * valid)[:, None] * abs(base) ** 2
            # The two conjugate kernels have independent lengths. Their
            # generating function is 1/((1-Ax)(1-conj(A)x)).
            previous = np.zeros_like(weights)
            current = np.ones_like(weights)
            for total in range(order + 1):
                result[total] += np.mean(weights * current)
                previous, current = (
                    current,
                    2 * ratio.real * current - abs(ratio) ** 2 * previous,
                )
    assert sorted(seen) == list(range(-m // 2, 0)) + list(range(1, m // 2))
    return result, worst_kernel


def inverse(coeff, multiplicity, order):
    """Degree n means k copies of the defect plus n-k geometric repetitions."""
    delta = np.r_[0.0, coeff[:order]]
    power = np.zeros_like(delta)
    power[0] = 1
    series = power.copy()
    for k in range(1, order + 1):
        power = np.convolve(power, delta)[: order + 1]
        series += comb(multiplicity + k - 1, k) * power
    return series.sum()


def weights():
    """Integer checks of the dyadic exponent, sign bins and slot counts."""
    for p in (16, 20, 32, 63, 128):
        P, lam = 1 << p, p + 1
        q = pow2ceil(256 * lam)
        K = (P + p - 1) // p
        K0 = P
        assert K0 <= P and q * K <= 1024 * P
        # log2 of the bin coefficient b_D. The last term includes two
        # factors of two from the fair sign choices in the large bins.
        coeff = [
            d + min(0, d + 1 - q // 2) + (0 if d <= 2 * p else 2 + 4 * p - 2 * d)
            for d in range(q)
        ]
        assert max(coeff) <= 3 + 4 * p - q // 2
        per_label = 1 + log2_exact(q) + 3 * p
        for k in (1, 2, K // 2, K):
            emin = -log2_exact(K0) - k * (per_label + max(coeff))
            emax = -log2_exact(K0) - k * (per_label + min(coeff))
            assert 6 <= emin <= emax <= 2 * q * K
            # There are 2k base kernels and at most K-k extra slots.
            assert (2 * k + K - k) * q <= 2048 * P
        for d in (0, 2 * p, 2 * p + 1, q // 2 - 1, q // 2, q - 1):
            b = Fraction(1 << d) * min(1, Fraction(2 << d, 1 << (q // 2)))
            if d > 2 * p:
                b *= Fraction(4 * P**4, 1 << (2 * d))
            assert b == Fraction(2) ** coeff[d]
            exponent = -log2_exact(K0) - 2 * (per_label + coeff[d])
            assert (
                Fraction(63, 64 * K0 * (2 * q * P**3) ** 2 * 2**exponent)
                == 63 * b**2 / 64
            )
        assert 16 * q * P**4 * (P // q // 2 - 1) * P**2 <= 1 << (q // 2)
    for n in range(1, 65):
        for k in range(1, n + 1):
            assert comb(n + k - 1, 2 * k - 1) <= 4**n


def recenter():
    """Check exact coefficient shifting, digit weights and phase signs."""
    a = [
        Fraction(1, 2),
        Fraction(-3, 4),
        Fraction(1, 8),
        Fraction(1, 8),
        Fraction(1, 16),
    ]
    z = Fraction(271, 1024)
    z0 = Fraction(1, 4)
    b = [
        sum(a[i] * comb(i, j) * z0 ** (i - j) for i in range(j, len(a)))
        for j in range(len(a))
    ]
    scale = 8
    t = scale**3 * (z - z0)
    u = [c * Fraction(scale, scale ** (2 * j)) for j, c in enumerate(b)]
    assert sum(c * t**j / scale ** (1 + j) for j, c in enumerate(u)) == sum(
        c * z**j for j, c in enumerate(a)
    )
    for k in range(1, 7):
        p = 8
        n = 2 * k + 1
        h = 3 * n + 1
        w = p + 2 * k * p + n * (p + 1)
        E = 32 * p * n + h - w
        assert Fraction(63, 64 * 2**E * 2**w) == Fraction(
            63, 64 * 2 ** (32 * p * n + h)
        )
    # Toy exponent sizes reveal contributions beyond the first degree.
    z = phase(-1 / 128)
    z0 = (round(z.real * 256) + 1j * round(z.imag * 256)) / 256
    c = np.array([0.02 + 0.03j, -0.07 + 0.01j, 0.125j, 0.1 - 0.1j, 0.05])
    c[0] -= np.polynomial.polynomial.polyval(z, c) - (0.0002 + 0.0001j)
    b = np.array(
        [
            sum(c[i] * comb(i, j) * z0 ** (i - j) for i in range(j, len(c)))
            for j in range(len(c))
        ]
    )
    t = 8**3 * (z - z0)
    u = b * 8.0 ** (1 - 2 * np.arange(len(c)))
    total_err = 0.0
    for conjugate in (False, True):
        data = u.conj() if conjugate else u
        x = t.conjugate() if conjugate else t
        delta = sum(v * x**j / 8 ** (j + 1) for j, v in enumerate(data))
        direct = np.polynomial.polynomial.polyval(z, c)
        if conjugate:
            direct = direct.conjugate()
        total_err = max(total_err, abs(delta - direct))
        restore = sum(comb(11 + k - 1, k) * delta**k for k in range(9))
        total_err = max(total_err, abs(restore * (1 - direct) ** 11 - 1))
    assert total_err < 2e-13
    assert Fraction(7, 8) * Fraction(63, 64) ** 3 > Fraction(79, 100)
    assert Fraction(3, 4) * Fraction(63, 64) > Fraction(72, 100)
    return total_err


def main():
    print("Shifted polynomial and inverse maximum error %.3g" % recenter())
    for q in (2, 4, 6, 8, 16, 32):
        predicate(q, 8)
    print("Omission predicate passed for six even word widths.")
    for m, r in ((4, 2), (16, 2), (4, 4), (4, 6)):
        tau = (1 - defect(m)) ** (r // 2 - 1)
        err = abs(dense(m, r) - tau)
        print(
            "Entrywise projection passed. Dense trace M=%d r=%d, error %.3g"
            % (m, r, err)
        )
        assert err < 2e-12
    bad = abs(dense(4, 4, project=False) - (1 - defect(4)))
    assert bad > 1e-3
    print("Negative control without projection, discrepancy %.3g" % bad)
    for m, cutoff in ((64, 4), (64, 16), (256, 4), (256, 16)):
        delta = defect(m)
        coeff, kernel_err = expansion(m, cutoff, 40)
        defect_err = abs(coeff.sum() - delta)
        errors = [abs((1 - delta) ** 3 * inverse(coeff, 3, n) - 1) for n in (4, 12, 40)]
        print(
            "M=%d cutoff=%d, kernel %.3g, defect %.3g, inverse at 4/12/40 terms %s"
            % (
                m,
                cutoff,
                kernel_err,
                defect_err,
                " / ".join("%.3g" % e for e in errors),
            )
        )
        assert max(kernel_err, defect_err, errors[-1]) < 2e-12
        # At order 12 the smallest errors are already near machine precision.
        assert errors[0] > 1e-7 and errors[1] < 1e-10
        assert errors[-1] <= errors[1] + 2e-15
    weights()
    print(
        "Exact bin weights, normalization, length counts and gate budget checks passed."
    )


if __name__ == "__main__":
    main()
