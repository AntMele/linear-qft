"""Finite register checks for postponed readout, injection and rotation synthesis."""
from itertools import product
from math import pi
import numpy as np
from audit import rand, fourier, weyl, eps, rng


def delayed(d):
    # Two actual rounds on a random entangled input. R,S (old checks), A,B
    # (intermediate), C,D (last), E (untouched reference). Check measurements
    # in the computational/Fourier bases. The second round may also swap data.
    ff = fourier(d)
    e = np.arange(d)
    omega = np.exp(2j * pi / d)

    def add(x, i, j, pm):
        a = np.moveaxis(x, (i, j), (0, 1))
        z = a[e[:, None], (e[None, :] - pm * e[:, None]) % d]
        return np.moveaxis(z, (0, 1), (i, j))

    def interact(x, of):
        return add(add(x, of + 2, of, 1), of + 1, of + 3, -1)

    def outcome(z, r, t):
        return np.einsum("s,s...->...", ff[:, t].conj(), z[r])

    def frame(x, k, a, b):
        return np.moveaxis(np.tensordot(weyl(d, a, b), x, axes=(1, k)), 0, k)

    def rho(x):
        return np.outer(x.ravel(), x.ravel().conj())

    n = 0
    worst = 0.0
    for swap in [False, True]:
        z = interact(rand((d, d, d, d, d, d, 2)), 0)
        if swap:
            z = z.swapaxes(4, 5)
        postponed = interact(z, 2)
        for r, t in product(range(d), repeat=2):
            # Also check corrections that are intentionally wrong and on both wires.
            old = outcome(z, r, t)
            # pending factors on A,B are T_a Z_b and T_c Z_f.
            for a, b, c, g in [
                (0, 0, (r - t) % d, (r + t + 1) % d),
                (1, 2, -1, 1),
                (r + 2, t - 1, r - 2, t + 3),
            ]:
                corrected = frame(frame(old, 0, a, b), 1, c, g)
                immediate = interact(corrected, 0)
                for rr, tt in product(range(d), repeat=2):
                    # C -> A, B -> D with control B and subtraction.
                    # Through C -> A, C gets Z_{-b}; through B -> D, D gets T_{-c}.
                    logical = outcome(immediate, (rr + a) % d, (tt + g) % d)
                    raw = outcome(outcome(postponed, r, t), rr, tt)
                    real = frame(frame(raw, 0, 0, -b), 1, -c, 0)
                    if swap:
                        logical = logical.swapaxes(0, 1)
                        real = real.swapaxes(0, 1)
                    delta = np.max(abs(rho(real) - rho(logical)))
                    assert delta < eps, (d, r, t, rr, tt, a, b, c, g, delta)
                    worst = max(worst, delta)
                    n += 1
    print(
        "Delayed measurements with entangled reference",
        d,
        n,
        "branches",
        f"{worst:.2e}",
    )


def rotation_tests():
    tol = 1e-10
    worst = 0.0
    cases = 0
    for theta in [0, pi / 2, -pi / 4, 2 * pi, pi, *rng.uniform(-20, 20, 40)]:
        goal = np.diag([1, np.exp(1j * theta)])
        for k in range(1, 11):
            N = 2**k
            for b in [0, 1]:
                a = np.array([np.cos(b * theta), np.sin(b * theta)])
                u = np.rint(N * (1 + a) / 2).astype(int)
                # Independent vector simulation in the basis before unpreparing Hadamards.
                z = (
                    (1 - 2 * (np.arange(N)[None, :] >= u[:, None]))
                    * np.array([[1], [1j]])
                ).ravel() / np.sqrt(2 * N)
                s = np.ones(2 * N) / np.sqrt(2 * N)
                w = z - 2 * s * np.vdot(s, z)
                w = 2 * z * np.vdot(z, w) - w
                err = np.linalg.norm(w - goal[b, b] * s)
                worst = max(worst, err * N)
                cases += 1
                assert err * N < 6
    print(
        "Amplified comparison rotations",
        cases,
        "max isometry error / 2^(-k)",
        round(worst, 6),
    )
    # Verify both injection outcomes, the fresh-state law and corrections.
    for tbits in range(1, 9):
        for a in range(-(2**tbits), 2**tbits):
            theta = 2 * pi * a / 2**tbits
            A0 = np.eye(2, dtype=complex)
            target = np.diag([1, np.exp(1j * theta)])
            for j in range(tbits):
                e = np.exp(1j * theta * 2**j)
                K0 = np.diag([1, e]) / np.sqrt(2.0)
                K1 = np.diag([e, 1]) / np.sqrt(2.0)
                for K in (K0, K1):
                    assert np.max(abs(2 * K.conj().T @ K - np.eye(2))) < tol
                A = K0 @ A0
                assert np.max(abs(A / A[0, 0] - target)) < tol
                A0 = K1 @ A0
            assert np.max(abs(A0 / A0[0, 0] - target)) < tol
    print("Dyadic digit injections, including the all-failure history, passed")


def counters():
    for b in range(1, 5):
        d = 2**b
        for seq in [
            np.zeros(13 * d**2, int),
            np.arange(13 * d**2) % d,
            rng.integers(0, d, size=13 * d**2),
        ]:
            count = np.zeros(d, int)
            loads = np.zeros((2, 2 * d - 1), int)
            for a in seq:
                t = count[a] % d
                count[a] += 1
                loads[0, t + d - 1] += 1
                loads[1, a - t + d - 1] += 1
            assert loads.max() <= len(seq) // d + d
    # Enumerate the finite digit sequences that an adaptive policy could produce.
    for b in [2, 3, 4]:
        for seq in product(range(b), repeat=7):
            count = np.zeros(b, int)
            loads = np.zeros((2, 2 * b - 1), int)
            for a in seq:
                t = count[a] % b
                count[a] += 1
                loads[0, t + b - 1] += 1
                loads[1, a - t + b - 1] += 1
            assert loads.max() <= sum((count + b - 1) // b) <= len(seq) / b + b
    print("Adversarial and exhaustive balancing tests passed")


def adaptive_instrument():
    # Build the measurement bra directly for every outcome of a Fourier readout
    # and compare it with the ideal Fourier bra up to the exact bit order.
    worst = 0
    for q in range(1, 10):
        M = 2**q
        g = fourier(M).conj().T
        for t in range(M):
            y = np.ones(1, complex)
            for k in range(q):
                r = t % (1 << k)
                bit = (t >> k) & 1
                y = np.kron(
                    y,
                    np.array([1, (-1) ** bit * np.exp(-2j * pi * r / 2 ** (k + 1))])
                    / np.sqrt(2),
                )
            worst = max(worst, max(abs(y - g[t])))
    assert worst < eps
    print("All Griffiths-Niu bras checked up to width 9", f"{worst:.2e}")


if __name__ == "__main__":
    for d in (2, 4, 8):
        delayed(d)
    adaptive_instrument()
    rotation_tests()
    counters()
