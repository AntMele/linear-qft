"""Finite tests for Appendix I. Toy circuits use a repetition code and
ideal dyadic rotations. The code only tests the logic of label erasure.
The promised asymptotic error estimate needs much larger parameters.
"""
from itertools import product
from functools import lru_cache

import numpy as np


def phase(turns):
    return np.exp(2j * np.pi * (np.asarray(turns) % 1))


def qft(n):
    v = np.arange(n)
    return phase(np.outer(v, v) / n) / np.sqrt(n)


def fw_step(a, bit, axis):
    n = a.shape[axis]
    labels = np.arange(n)
    # A true coherent Hadamard, including the relative minus sign.
    return (
        np.take(a, labels & ~bit, axis=axis)
        + np.take(a, labels | bit, axis=axis)
        * (1 - 2 * ((labels & bit) != 0)).reshape(
            [n if i == axis else 1 for i in range(a.ndim)]
        )
    ) / np.sqrt(2)


def trunc_qft(p, w):
    # Apply the gates in the usual forward order. Axes of the state
    # correspond to output rows and input columns, respectively.
    m = 1 << p
    v = np.arange(m)
    U = np.eye(m, dtype=complex)
    for j in range(p - 1, -1, -1):
        U = fw_step(U, 1 << j, 0)
        for i in range(max(0, j + 1 - w), j):
            U *= phase(((v >> i) & (v >> j) & 1) / 2 ** (j - i + 1))[:, None]
    rev = [int(format(i, f"0{p}b")[::-1], 2) for i in range(m)]
    return U[rev]


def fixed_kernel(p, w):
    m = 1 << p
    t, r = np.ogrid[:m, :m]
    e = (r - t) % m
    by_gates = abs(trunc_qft(p, w).conj().T @ qft(m)).T ** 2
    prediction = np.ones_like(by_gates)
    prev = np.zeros(m)
    for j in range(p):
        eta = (r % (1 << max(0, j + 1 - w))) / 2 ** (j + 1)
        x = np.pi * e / 2 ** (j + 1)
        prediction *= np.cos(x - np.pi * eta) ** 2
        sj = np.sum(by_gates * np.sin(x) ** 2, axis=1)
        assert np.all(sj <= 0.75 * prev + 2 * np.pi**2 * 4.0 ** (-w) + 1e-12)
        prev = sj
        transition = ((e >> j) ^ ((e << 1) >> j)) & 1
        assert (
            np.max((by_gates * transition).sum(axis=1))
            <= 16 * np.pi**2 * 4.0 ** (-w) + 1e-12
        )
    assert np.max(abs(by_gates - prediction)) < 1e-12
    return by_gates


@lru_cache(None)
def decoded(p, w):
    m = 1 << p
    probs = fixed_kernel(p, w)
    out = np.zeros_like(probs)
    r = np.array(list(product(range(m), repeat=3)))
    prev = carry = np.zeros_like(r)
    estimate = np.zeros(len(r), dtype=int)
    for j in range(p):
        rj = (r >> j) & 1
        votes = rj ^ carry ^ prev
        bit = (votes.sum(axis=1) >= 2).astype(int)
        estimate += bit << j
        prev = rj ^ carry ^ bit[:, None]
        carry = (carry + bit[:, None] + prev) >> 1
    for t in range(m):
        weights = probs[t, r].prod(axis=1)
        out[t] = np.bincount(estimate, weights=weights, minlength=m)
        # Compare with the probability that any original plane sees
        # at least two transitions. Never condition on decoding success.
        e = (r - t) % m
        g = e ^ (e << 1)
        bad = np.zeros(len(r), dtype=bool)
        for j in range(p):
            bad |= ((g >> j) & 1).sum(axis=1) >= 2
        assert np.all(estimate[~bad] == t)
        assert 1 - out[t, t] <= weights[bad].sum() + 1e-12
    assert np.max(abs(out.sum(axis=1) - 1)) < 1e-12
    return out


def single(v, g, axis):
    return np.moveaxis(np.tensordot(g, v, axes=(1, axis)), 0, axis)


def erasure(p, w):
    """Simulate forward estimation, XOR and the actual inverse on all columns."""
    m = 1 << p
    f = qft(m)
    v = trunc_qft(p, w)
    probs = decoded(p, w)
    a, y, b, c, d = np.ogrid[:m, :m, :m, :m, :m]
    shift = b + c + d
    # Joint majority decoder as an XOR on the data, with all failure branches.
    est, carry, prev = 0, 0, 0
    received = np.indices((m, m, m), dtype=int)
    for j in range(p):
        bits = (received >> j) & 1
        vote = bits ^ prev ^ carry
        digit = (vote.sum(axis=0) >= 2).astype(int)
        est = est + (digit << j)
        prev = bits ^ digit ^ carry
        carry = (carry + digit + prev) >> 1
    diff = []
    comp = []
    for t in range(m):
        state = np.zeros((m,) * 5, complex)
        state[t] = f[:, t, None, None, None] / np.sqrt(m**3)
        # Subtract each auxiliary computational word from the Fourier word.
        state = state[a, (y + shift) % m, b, c, d]
        for ax in (2, 3, 4):
            state = single(state, v.conj().T, ax)
        state = state[a ^ est, y, b, c, d]
        for ax in (4, 3, 2):
            state = single(state, v, ax)
        state = state[a, (y - shift) % m, b, c, d]
        comp.append(state[0].sum(axis=(1, 2, 3)) / np.sqrt(m**3))
        state[0] -= f[:, t, None, None, None] / np.sqrt(m**3)
        diff.append(state.ravel())
    D = np.stack(diff, axis=1)
    block = np.stack(comp, axis=1)
    gram = D.conj().T @ D
    expected = 2 * np.diag(1 - probs.diagonal())
    err = max(np.max(abs(gram - expected)), np.max(abs(block - f * probs.diagonal())))
    assert err < 1e-12
    return err


def lifted_carries():
    """Nontrivial lifted XOR encoder (x,y,x+y,x+y,x), including its carries."""
    size = 0
    rng = np.random.default_rng(180912)
    worst = 0
    for p in (2, 3, 5, 8, 15):
        m = 1 << p
        n = 4000
        x, y = rng.integers(0, m, size=(2, n))
        enc = np.array([x, y, x + y, x + y, x]) % m
        # Construct independent plane choices with at most one transition/plane.
        flips = np.zeros_like(enc)
        carry = np.zeros_like(enc)
        prev = np.zeros_like(enc)
        for j in range(p):
            errors = rng.integers(0, 6, size=n)
            chosen = np.arange(5)[:, None] == errors
            bit = chosen ^ prev
            prev = bit
            flips += bit << j
        obs = (enc + flips) % m
        # Nearest binary word is unique for one error.
        code = np.array([[a, b, a ^ b, a ^ b, a] for a, b in product((0, 1), repeat=2)])
        xhat, yhat = 0, 0
        prev = np.zeros_like(enc)
        offset = np.zeros_like(enc)
        for j in range(p):
            low = (1 << j) - 1
            offset[2] = offset[3] = ((xhat & low) + (yhat & low)) >> j
            plane = (obs >> j) & 1
            r = plane ^ offset ^ prev ^ carry
            dist = (r.T[:, None, :] != code[None, :, :]).sum(axis=2)
            assert dist.min(axis=1).max() <= 1
            k = np.argmin(dist, axis=1)
            word = code[k].T
            xhat += word[0] << j
            yhat += word[1] << j
            digits = word ^ offset
            prev = plane ^ carry ^ digits
            carry = (digits + prev + carry) >> 1
            assert np.array_equal(prev, (flips >> j) & 1)
            worst = max(worst, int(np.max(offset + carry)))
        assert np.array_equal(xhat, x) and np.array_equal(yhat, y)
        size += n
    assert worst == 2
    print("Lifted-encoder and additive carry trials:", size)


if __name__ == "__main__":
    count = 0
    for p in range(1, 9):
        for w in range(1, p + 1):
            fixed_kernel(p, w)
            count += 4**p
    print("Inverse readout probabilities checked against gates:", count)
    err = max(erasure(p, w) for p in (1, 2, 3) for w in range(1, p + 1))
    print(
        "Worst discrepancy in zero block or error Gram after reversal:",
        format(err, ".3g"),
    )
    lifted_carries()
    print("Label tests passed.")
