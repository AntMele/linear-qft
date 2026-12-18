"""Check the overlapping block circuit, unequal end blocks and the padding map."""
import numpy as np


def ft(n):
    v = np.arange(n)
    return np.exp(2j * np.pi * ((v[:, None] * v[None, :]) % n) / n) / np.sqrt(n)


def apply(state, matrix, axis, count=1):
    old = state.shape
    trans = np.moveaxis(state, list(range(axis, axis + count)), list(range(count)))
    data = matrix @ trans.reshape(matrix.shape[1], -1)
    return np.moveaxis(
        data.reshape(trans.shape), list(range(count)), list(range(axis, axis + count))
    ).reshape(old)


def compare(n, b):
    N = 1 << n
    dims = [1 << min(b, n - i) for i in range(0, n, b)]
    L = len(dims)
    natural = np.eye(N, dtype=complex).reshape(*dims, N)
    composed = natural.copy()
    # Full matrix for (8), using the explicit interword phase.
    for i, d in enumerate(dims):
        natural = apply(natural, ft(d), i)
        if i + 1 < L:
            q = dims[i + 1]
            phase = np.exp(2j * np.pi * np.outer(np.arange(d), np.arange(q)) / (d * q))
            natural *= phase.reshape((1,) * i + (d, q) + (1,) * (L - i - 1))
    # Independently use only QFTs, permutations and inverse QFTs in (11).
    calls = 0
    if L == 1:
        composed = apply(composed, ft(N), 0)
        calls += 1
    for i in range(L - 1):
        a, d = dims[i : i + 2]
        if i > 0:
            composed = apply(composed, ft(a).conj().T, i)
            calls += 1
        W = ft(a * d).reshape(d, a, a * d).swapaxes(0, 1).reshape(a * d, a * d)
        composed = apply(composed, W, i, 2)
        calls += 1
    assert calls == max(1, 2 * L - 3)
    err = np.max(abs(composed - natural))
    assert err < 1e-12
    perm = list(reversed(range(L))) + [L]
    ans = composed.transpose(perm).reshape(N, N)
    dist = np.linalg.norm(ans - ft(N), ord=2)
    assert dist <= 2 * np.pi * max(0, L - 2) * 2 ** (-b) + 2.0e-12
    return err


def main():
    error = [compare(n, b) for n in range(1, 9) for b in range(1, n + 3)]
    print(
        "Block widths and register sizes:",
        len(error),
        "maximum discrepancy",
        format(max(error), ".3g"),
    )
    count = 0
    for P in range(1, 10):
        F = ft(2**P)
        for s in range(1, P + 1):
            t = 2 ** (P - s)
            target = np.tile(ft(2**s), (t, 1)) / np.sqrt(t)
            assert np.max(abs(F[:, ::t] - target)) < 1e-13
            assert np.max(abs(F.conj().T @ target - np.eye(2**P)[:, ::t])) < 1e-12
            count += 1
    print("Forward and adjoint padding pairs:", count)
    cases = 0
    for n in [*range(1, 128), 2**20, 2**20 + 1, 2**40 - 1]:
        for m in {1, 2, 7, n, 8 * n, n.bit_length()}:
            for cdenom in (1, 4, 256, 2**12):
                # c0 = 1/cdenom. Check with integer exponents before
                # exponentiation to avoid underflow for tiny errors.
                C = max(5, 2 * cdenom)
                b = 1 << (C * (m + (2 * n - 1).bit_length()) - 1).bit_length()
                L = (n + b - 1) // b
                P = 2 * b
                Q = max(1, 2 * L - 3)
                assert Q * P <= 4 * n + 2 * b and Q <= 2 * n
                assert P // cdenom >= m + 2 + (Q - 1).bit_length()
                if L >= 3:
                    assert b >= m + 5 + (L - 3).bit_length()  # 2 pi < 8
                cases += 1
    print("Final error and resource bounds:", cases)
    print("Block checks passed.")


if __name__ == "__main__":
    main()
