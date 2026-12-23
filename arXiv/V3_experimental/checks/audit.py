"""Independent finite-dimensional regressions for the logarithmic-depth QFT.
These identify finite-dimensional mistakes. The proof gives the general estimates."""
from itertools import product
from math import log, pi
import numpy as np

rng = np.random.default_rng(41351937)
eps = 2.0e-10


def rand(dims):
    z = rng.normal(size=dims) + 1j * rng.normal(size=dims)
    return z / np.linalg.norm(z)


def fourier(d):
    return np.fft.ifft(np.eye(d), axis=0, norm="ortho")


def weyl(d, a, c):
    return np.roll(np.diag(np.exp(2j * pi * np.arange(d) * c / d)), a, axis=0)


def f(x, i, dag=False):
    return (np.fft.fft if dag else np.fft.ifft)(x, axis=i, norm="ortho")


def c(x, i):
    dims = x.shape
    d, r = dims[i : i + 2]
    h = np.exp(2j * pi * np.outer(np.arange(d), np.arange(r)) / (d * r))
    return x * h.reshape((1,) * i + h.shape + (1,) * (len(dims) - 2 - i))


def pre(x, i):
    return f(c(f(x, i), i), i, True)


def blocks(n, b):
    ds = [2 ** min(n - v, b) for v in range(0, n, b)]
    L = len(ds)
    N = 2**n
    x = np.eye(N, dtype=complex).reshape(*ds, N)

    def flip(x):
        return x.transpose(*reversed(range(L)), L).reshape(N, N)

    y = x.copy()
    z = x.copy()
    w = x.copy()
    # Sequential, two products of conjugated phase gates, five layers.
    for i in range(L):
        y = f(y, i)
        if i + 1 < L:
            y = c(y, i)
    for parity in (1, 0):
        for i in range(parity, L - 1, 2):
            z = pre(z, i)
    for i in range(L):
        z = f(z, i)
    for i in range(1, L, 2):
        w = f(w, i)
    for i in range(1, L - 1, 2):
        w = c(w, i)
    for i in range(L):
        w = f(w, i, i % 2 == 1)
    for i in range(0, L - 1, 2):
        w = c(w, i)
    for i in range(1, L, 2):
        w = f(w, i)
    U = flip(y)
    W = flip(w)
    P = flip(z)
    F = fourier(N)
    assert np.max(abs(W - P)) < eps
    err = 2 * pi * max(L - 2, 0) / 2**b
    assert np.linalg.norm(U - F) / np.sqrt(N) < err + eps
    local = (
        (4 * pi * pi + 4) * sum(2 / h for h in range(1, 2 ** (b - 1) + 1)) / (2**b)
    )
    assert np.linalg.norm(W - U) / np.sqrt(N) < ((L - 1) // 2) * np.sqrt(local) + eps
    if L <= 2:
        assert np.max(abs(W - F)) < eps
    if N <= 16:
        # Include reference in twirl by comparing entire normalized Choi matrices.
        E = F.conj().T @ W
        mix = np.zeros((N * N, N * N), complex)
        twirl = mix.copy()
        total = 0
        for a, t in product(range(N), repeat=2):
            A = weyl(N, a, t)
            outs = weyl(N, t, -a)
            assert np.max(abs(F @ A.conj().T @ F.conj().T - outs)) < eps
            z = (F.conj().T @ outs @ W @ A).ravel() / np.sqrt(N)
            twirl += np.outer(z, z.conj()) / N**2
            coeff = np.vdot(A, E) / N
            z = A.ravel() / np.sqrt(N)
            mix += abs(coeff) ** 2 * np.outer(z, z.conj())
            if (a, t) != (0, 0):
                total += abs(coeff) ** 2
        assert np.max(abs(mix - twirl)) < eps
        assert abs(1 - abs(np.trace(E) / N) ** 2 - total) < eps
        assert 2 * total <= 2 * np.linalg.norm(W - F) ** 2 / N + eps


def commutator():
    worst = 0.0
    cases = 0
    for b in range(1, 9):
        d = 2**b
        u = np.arange(d)
        h = np.minimum(u, d - u)
        z = h[1:] / d
        for left in [0, 0.001, 0.23, 0.5, 0.75, 0.99999, 1 - 1 / d]:
            a = np.exp(2j * pi * left * u / d)
            # offset k is the row index minus the column index.
            diff = abs(a[(u[:, None] + u[None, :]) % d] - a[None, :]) ** 2
            costs = diff.mean(axis=1)
            assert np.all(costs[1:] <= 4 * z + 4 * pi * pi * z * z + eps)
            for right in [0, 1e-12, 0.11, 0.5, 0.7, 0.999999, 1 - 1 / d]:
                v = np.fft.fft(np.exp(2j * pi * right * u / d)) / d
                assert np.all(abs(v[1:]) * h[1:] <= 1 + eps)
                worst = max(worst, (costs * abs(v) ** 2).sum() * d / (1 + log(d)))
                cases += 1
    print(
        "Local phase commutators",
        cases,
        "largest scaled squared error",
        round(worst, 6),
    )


if __name__ == "__main__":
    cases = 0
    for n in range(1, 10):
        for b in range(1, n + 1):
            blocks(n, b)
            cases += 1
    print(
        "Parallel layers checked on",
        cases,
        "layouts incl. shorter final blocks, full Weyl twirl for n<=4",
    )
    commutator()
