"""Finite audit of the two mask correlations and the change of modulus.

For p=2, Q=16, evaluate the complete transcript vector, with carries, for
the repetition code on one word. Use all masks, including failed syndromes.
Compare literal projections onto accepted transcripts with the formula in
Appendix B and check both partial Fourier spectra after each correlation.
"""
import numpy as np


def e(a):
    return np.exp(2j * np.pi * (np.asarray(a) % 1))


def band(q, w):
    n = q.bit_length() - 1
    V = np.arange(q)
    k = np.zeros((q, q), int)
    for i in range(n):
        for j in range(max(n - w - i, 0), n - i):
            k += np.outer(V >> i & 1, V >> j & 1) << (i + j)
    return e(k / q)


def candidate(r, s):
    data = r & s
    return data, data ^ r, data ^ s


def fw_step(a, bit, axis):
    i = np.arange(a.shape[axis])
    signs = 1 - 2 * ((i & bit) != 0)
    return (
        np.take(a, i & ~bit, axis=axis)
        + np.take(a, i | bit, axis=axis)
        * signs.reshape([len(i) if j == axis else 1 for j in range(a.ndim)])
    ) / np.sqrt(2)


def decode(amps):
    q = amps.shape[0]
    u, r, s = np.ogrid[:q, :q, :q]
    for j in reversed(range(q.bit_length() - 1)):
        bit = 1 << j
        amps = fw_step(fw_step(amps, bit, 1), bit, 2)
        h = (u + r % bit + s % bit) >> j
        amps *= 1 - 2 * (h & (r >> j) & (s >> j) & 1)
    return amps


def tensor4(q):
    # Fourier masks for a direct computation of the transcript formula.
    # For q=16, storing all q^5 entries here is inexpensive.
    u, r, s, a, b = np.ogrid[:q, :q, :q, :q, :q]
    c, d, f = candidate(a, b)
    parity = np.array([1 - 2 * (i.bit_count() & 1) for i in range(q)])
    signs = parity[((u + r + s) % q & c) ^ (r & d) ^ (s & f)]
    return signs.reshape(q, q * q, q * q)


def corr(rows):
    return np.array(
        [
            np.sum(np.roll(rows, -x, axis=0) * rows.conj()) / len(rows)
            for x in range(len(rows))
        ]
    )


def check_axis(r, axis):
    f = np.fft.fft(r, axis=axis) / r.shape[axis]
    assert np.max(abs(f.imag)) < 2e-12
    assert np.min(f.real) > -2e-12
    assert np.max(f.real.sum(axis=axis)) <= 1 + 2e-12
    return f


def change_modulus(H, p):
    M, T, Q = 2**p - 1, 2**p + 1, 2 ** (2 * p)
    x, t = np.ogrid[:M, :M]
    dx = (x + t) % M - t
    a = dx[:, None, :, None]
    b = dx[None, :, None, :]
    R = np.mean(e(-a * b / (M * Q)) * H[a % Q, T * b % Q], axis=(2, 3))
    assert np.max(abs(R)) <= 1 + 1e-12
    # Compare against both mixtures, including the nonintegral frequencies.
    errors = []
    for axis, scale, other in [(0, 1, T), (1, T, 1)]:
        actual = np.moveaxis(check_axis(R, axis), axis, 0)
        predict = np.zeros_like(actual)
        spec = np.moveaxis(check_axis(H, axis), axis, 0)
        for y in range(M):
            for d in dx[y]:
                alpha = (M * scale * np.arange(Q) - d) / Q
                delta = alpha[None, :] - np.arange(M)[:, None]
                law = abs(e(np.arange(M)[:, None, None] * delta / M).mean(axis=0)) ** 2
                assert np.max(abs(law.sum(axis=0) - 1)) < 2e-12
                predict[:, y] += law @ spec[:, (d * other) % Q] / M
        errors.append(np.max(abs(actual - predict)))
    assert max(errors) < 2e-12
    return max(errors)


def run(w, cutoff, signs):
    p = 2
    q = 2 ** (2 * p)
    u, r, s = np.ogrid[:q, :q, :q]
    retained = band(q, w)
    accept = np.array(
        [
            [sum(z.bit_count() for z in candidate(a, b)) <= cutoff for b in range(q)]
            for a in range(q)
        ]
    )

    def evaluate(y, z, inner):
        Y = (-y - z) % q
        raw = (
            retained[(u + r + s) % q, y]
            * retained[r, Y]
            * retained[s, Y]
            * e(-u * y / q)
        )
        raw *= e((r + s) * z / q) * inner
        literal = decode(raw / q)
        direct = (raw.reshape(q, 1, q * q) @ signs).reshape(q, q, q) / (q * q)
        return literal[:, accept], np.max(abs(literal - direct))

    worst = 0.0
    B = np.empty((q, q), complex)
    for y in range(q):
        f, err = evaluate(y, 0, 1)
        worst = max(worst, err)
        B[:, y] = corr(f)
    check_axis(B, 0)
    A = np.zeros_like(B)
    for y in range(q):
        for z in range(q):
            f, err = evaluate(y, z, B[z, (r + s) % q])
            worst = max(worst, err)
            A[:, y] += corr(f) / q
    assert worst < 2e-12
    check_axis(A, 0)
    H = np.array([corr(row[:, None]) for row in A])
    check_axis(H, 0)
    check_axis(H, 1)
    if w == 4:
        assert np.max(abs(H - 1)) < 2e-13
    disp = change_modulus(H, p)
    print(
        f"w={w}, cutoff={cutoff}, max transcript discrepancy {worst:.3g}, "
        f"max cyclic spectral discrepancy {disp:.3g}"
    )


def test_lift():
    # A nonintegral cyclic frequency without signed averaging generally
    # has complex Fourier coefficients. With averaging they are squares.
    worst = 0.0
    counter = 0.0
    tested = 0
    for p in (2, 3, 4, 5):
        m = 2**p - 1
        val = np.arange(m)
        delta = (val[:, None] + val) % m - val
        for alpha in (1 / 3, -1.7, m / 2, m - 0.01, m - 1):
            imp = e(alpha * delta / m).mean(axis=1)
            raw = e(alpha * val / m)
            freq = np.fft.fft(imp) / m
            direct = np.fft.fft(raw) / m
            worst = max(worst, np.max(abs(freq - abs(direct) ** 2)))
            counter = max(counter, np.max(abs(direct.imag)))
            tested += m
    assert worst < 1e-12
    assert counter > 0.1
    print(
        f"Cyclic kernel entries {tested}, max error {worst:.3g}, "
        f"imaginary part without averaging {counter:.3g}"
    )


if __name__ == "__main__":
    signs = tensor4(16)
    for w, cutoff in [(2, 1), (3, 2), (4, 1)]:
        run(w, cutoff, signs)
    test_lift()
    print("Both partial spectra and all cyclic kernel tests passed.")
