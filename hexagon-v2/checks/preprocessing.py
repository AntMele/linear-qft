"""Finite comparisons of the two classical preprocessing arguments.

These are small algebraic tests. They do not prove any asymptotic claim.
In particular, the small test windows are not meant to realize the
asymptotic choice of overlap width.
"""
from itertools import product

import numpy as np


def phase(turns):
    return np.exp(2j * np.pi * turns)


def fourier(n):
    return phase(np.outer(np.arange(n), np.arange(n)) / n) / np.sqrt(n)


def cubic(matrix):
    return 3 * matrix - 4 * (matrix @ matrix.conj().T) @ matrix


def successive_blocks():
    """Compare the two calls on adjacent blocks with the coupled transform."""
    for size in (2, 4, 8, 16):
        f = fourier(size)
        ident = np.eye(size)
        # Reorder the output of the long QFT and undo its second transform.
        split = fourier(size**2).reshape(size, size, -1).swapaxes(0, 1)
        actual = np.kron(ident, f.conj().T) @ split.reshape(size**2, -1)
        expected = np.kron(f, ident)
        coupling = phase(np.outer(np.arange(size), np.arange(size)) / size**2)
        assert np.max(np.abs(actual - coupling.reshape(-1, 1) * expected)) < 2e-13
    print("Two-call identity for successive blocks passed.")


def nearby_moduli():
    """Track both factors from rejecting the last incomplete quotient."""
    rng = np.random.default_rng(746)
    worst = 0.
    for m in (3, 5, 6, 8, 11):
        f = fourier(m)
        a = np.arange(m)
        for limit in (32, 64, 128):
            usable = limit - limit % m
            beta = usable / limit
            x = np.arange(usable) % m
            # A is a diagonal block with both phase and amplitude error.
            error = phase(.02 * rng.normal(size=f.shape)) * rng.uniform(.98, 1., f.shape)
            block = np.sqrt(m) * f * error
            coeff = f.conj().T @ block / np.sqrt(m)
            accepted = np.zeros(m)
            for y in range(m):
                compare = np.zeros_like(f)
                # Mask out the last incomplete cycle before unpreparing x.
                for r in x:
                    compare += np.roll(f, -r, axis=0) * block[r, y].conj() / limit
                assert np.max(np.abs(f.conj().T @ compare -
                                     np.diag(beta * coeff[:, y].conj()))) < 1e-13
                q = np.sum(np.abs(compare)**2, axis=0)
                majority = q**2 * (3 - 2*q)
                filtered = (f * majority) @ f.conj().T
                # Retain all the separate quotient registers in this calculation.
                prepared = block[x, y].reshape(-1, m) @ filtered.T / np.sqrt(limit)
                projected = np.sqrt(beta) * (f @ (coeff[:, y] * majority))
                assert np.max(np.abs(prepared.sum(axis=0) / np.sqrt(usable // m)
                                     - projected)) < 1e-13
                r = np.linalg.norm(prepared)**2
                amplified = cubic(prepared.reshape(-1, 1) / 2).reshape(-1, m)
                assert abs(1-np.linalg.norm(amplified)**2 - (1-r)**2*(4-r)/4) < 1e-13
                accepted[y] = np.linalg.norm(amplified @ f[:, y].conj())**2
            # Directly apply the second test, retaining the new quotient.
            for y in range(m):
                state = (phase(x * y / m) * accepted[x] / np.sqrt(limit)).reshape(-1, m)
                projector = np.outer(f[:, y], f[:, y].conj())
                actual = [np.vdot(state, np.roll(state, -i, axis=1) @ projector.T)
                          for i in a]
                wanted = phase(a * y / m) * beta * accepted.mean()**2
                worst = max(worst, np.max(np.abs(actual - wanted)))
                if beta != 1:
                    assert abs(actual[0] - accepted.mean()**2) > 1e-7
    assert worst < 2e-13
    print(f"Nearby moduli and both uniform labels, maximum error {worst:.3g}.")


def labels():
    """Include input-dependent errors, so a missing average can be detected."""
    rng = np.random.default_rng(9213)
    maximum = 0.
    missed_average = 0.
    tests = 0
    for m in (2, 4, 8, 16):
        f = fourier(m)
        for _ in range(12):
            amp = f * np.exp(.1j * rng.normal(size=f.shape)) * rng.uniform(.98, 1, f.shape)
            overlap = np.abs(np.diag(f.conj().T @ amp)) ** 2
            mu = overlap.mean()
            one = f * np.sqrt(m) * overlap[:, None]
            start = one / np.sqrt(m)
            # The second check projects the superposition on Fourier label y.
            two = np.zeros_like(one)
            for y in range(m):
                projected = np.outer(f[:, y], f[:, y].conj())
                for x in range(m):
                    shifted = np.roll(start[:, y], -x)
                    two[x, y] = np.vdot(start[:, y], projected @ shifted)
            maximum = max(maximum, np.max(np.abs(two - mu**2 * f * np.sqrt(m))))
            missed_average = max(missed_average, np.ptp(overlap))

            p = rng.uniform(.9, 1, m)
            pbar = p.mean()
            erased = sum(
                np.roll(f * p[None, :], -a, axis=1)
                * phase(-a * np.arange(m) / m)[:, None] for a in range(m)
            ) / m
            maximum = max(maximum, np.max(np.abs(erased - pbar * f)))
            b = round(2**9 / (2 * pbar)) / 2**9
            gamma = 3 * b * pbar - 4 * (b * pbar) ** 3
            actual = cubic(b * erased)
            maximum = max(maximum, np.max(np.abs(actual - gamma * f)))
            # Compare simultaneous two-word amplification with its ideal target.
            target = np.kron(f, f)
            batch = np.kron(actual, actual)
            direct = cubic(batch / (2 * gamma**2))
            corrected = (7 / 8)**2 * batch / gamma**2
            fast = cubic(corrected * (32 / 49))
            maximum = max(maximum, np.max(np.abs(target - direct)),
                          np.max(np.abs(direct - fast)))
            tests += 1
    assert maximum < 3e-13 and missed_average > .001
    print(f"{tests} noisy short batches, maximum entry error {maximum:.3g}.")


def window(m, count, width):
    """Contract the offsets directly, before and after the missing phase."""
    n = m**count
    f = fourier(m)
    chi = np.zeros(m)
    chi[:width] = 1 / np.sqrt(width)
    frequencies = np.arange(-m//2, m//2)
    kept = frequencies[np.abs(frequencies) < width]
    removed = frequencies[np.abs(frequencies) >= width]
    transformed = f @ chi
    delta = np.sum(np.abs(transformed[removed])**2)
    prob = (1-delta)**(count-1)
    # Evaluate the finite geometric-series quotient in the faster proof.
    h = max(2, round(m**.25))
    k = removed[:, None]
    z = phase(k / m)
    powers = z ** np.arange(h)
    a = powers.mean(axis=1)
    c = (powers @ np.arange(h-1, -1, -1)) / h**2
    alt = 4*h**2 / (m*width) * np.sum(
        np.abs((1-z[:, 0]**width) / 2)**2 * np.abs(c / (1-a))**2)
    assert abs(delta - alt) < 1e-13

    # Index the output by y and choose the signed high words separately.
    x = np.arange(n)
    digits = [(x // m**j) % m for j in reversed(range(count))]
    expected = fourier(n)
    result = np.zeros_like(expected)
    uncorrected = np.zeros_like(expected)
    for ks in product(kept, repeat=count-1):
        y = (np.arange(n) - sum(k*m**(i+1) for i, k in enumerate(ks))) % n
        w = [(y // m**i) % m for i in range(count)]
        for ds in product(range(width), repeat=count-1):
            turns = np.outer(w[-1], digits[-1]) / m
            repair = np.zeros_like(turns)
            coefficient = 1 / np.sqrt(n)
            for i, (k_i, d_i) in enumerate(zip(ks, ds)):
                s_i = (m * digits[i] + digits[i+1] + d_i) % (m*m)
                turns += np.outer(w[i] + m*k_i, s_i) / (m*m)
                beta = (x % m**(count-2-i)) / m**(count-2-i)
                repair += np.outer(w[i], beta-d_i)/(m*m) + k_i*beta / m
                coefficient *= chi[d_i] * transformed[k_i].conj() / np.sqrt(m)
            result += coefficient * phase(turns + repair)
            uncorrected += coefficient * phase(turns)
    err = np.max(np.abs(result - prob * expected))
    assert err < 2e-13
    assert np.max(np.abs(uncorrected-result)) > 1e-5
    # Only use a physical normalizer in the range of the two proofs.
    if prob > 7 / 8:
        direct = cubic((7/8)*result / (2*(7/8)*prob))
        fast = cubic((7/8)*result * (7/8)*(1-alt)**(1-count) * (32/49))
        assert np.max(np.abs(direct-expected)) < 3e-13
        assert np.max(np.abs(fast-expected)) < 3e-13
    print(f"M={m}, g={count}, W={width}, loss {delta:.5g}, maximum error {err:.3g}.")
    return 7/8 < prob < 1-1e-5


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    successive_blocks()
    nearby_moduli()
    labels()
    cases = [(4, 3, 2), (8, 3, 2), (8, 2, 3), (16, 2, 4), (16, 2, 6)]
    assert sum(window(*case) for case in cases) >= 1
