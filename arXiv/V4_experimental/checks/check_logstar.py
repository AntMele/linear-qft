"""Finite checks for the iterated-logarithmic-depth construction.

Run with Python 3.10+ and NumPy. These tests check identities and small
instances. They do not prove the asymptotic bounds or the synthesis theorem.
"""
from itertools import product
import numpy as np

rng = np.random.default_rng(20261225)


def same(x, y):
    np.testing.assert_allclose(x, y, atol=2e-10, rtol=2e-10)


def fourier(M):
    k = np.arange(M)
    return np.exp(2j * np.pi * np.outer(k, k) / M) / np.sqrt(M)


def state(*shape):
    v = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    return v / np.linalg.norm(v)


def frame(v, a, c, b, d):
    M = len(v)
    i = np.arange(M)
    phase = np.exp(2j * np.pi * (c * i[:, None] + d * i[None, :]) / M)
    return np.roll(v * phase[..., None], (a, b), axis=(0, 1))


def sum_gate(v, sign):
    return np.stack([np.roll(row, sign * x, axis=0) for x, row in enumerate(v)])


def bell():
    # Build the Choi tensor and contract disjoint measurement bras explicitly.
    # Check every classical record for a pair of inputs entangled with a reference.
    cases = 0
    for M, sign in product((2, 4), (1, -1)):
        f = fourier(M)
        psi = state(M, M, 3)
        choi = np.zeros((M,) * 4)
        for i, j in product(range(M), repeat=2):
            choi[i, j, i, (j + sign * i) % M] = 1 / M
        bras = {
            (r, t): np.roll(np.diag(f[:, t].conj()), r, axis=1)
            for r, t in product(range(M), repeat=2)
        }
        for r, t, s, u in product(range(M), repeat=4):
            out = np.einsum("xyk,ijab,xi,yj->abk", psi, choi, bras[r, t], bras[s, u])
            pushed = frame(sum_gate(psi, sign), r, -t + sign * u, s + sign * r, -u)
            same(out * M**2, pushed)
            same(np.linalg.norm(out) ** 2, 1 / M**4)
            cases += 1
    print(
        f"Cyclic Bell joins and propagation through both signed additions: {cases} branches"
    )


def encoder():
    # Check the whole unitary on an orthonormal input basis, retaining the inputs.
    cases = 0
    for M in (2, 4, 8):
        f = fourier(M)
        H = np.array([[1, 1], [1, 0]])
        y = np.indices((M, M)).reshape(2, -1)
        x = np.indices((M, M)).reshape(2, -1)
        i, j = (x[:, :, None] + (H.T @ y)[:, None, :]) % M
        for a, b in product(range(M), repeat=2):
            c, d = (H @ (a, b)) % M
            got = f[i, a] * f[j, b] / M
            want = np.outer(np.kron(f[:, a], f[:, b]), np.kron(f[:, c], f[:, d]))
            same(got, want)
            cases += 1
        # Cyclic dephasing must preserve all subnormalized reference states.
        v = state(M, 3)
        mix = (
            sum(
                np.outer(
                    np.roll(v, a, axis=0).ravel(), np.roll(v, a, axis=0).ravel().conj()
                )
                for a in range(M)
            )
            / M
        )
        w = f.conj().T @ v
        basis = np.kron(f, np.eye(3))
        target = np.zeros_like(mix)
        for t in range(M):
            target[3 * t : 3 * t + 3, 3 * t : 3 * t + 3] = np.outer(w[t], w[t].conj())
        same(basis.conj().T @ mix @ basis, target)
    print(f"Fourier transpose encoding: {cases} basis cases, plus reference dephasing")


def projected_odd_words():
    for d in range(1, 7):
        M = 1 << d
        f = fourier(M)
        word = np.zeros(M)
        word[0], word[M // 2] = 2**-0.5, -(2**-0.5)
        same(f.conj().T @ word, np.arange(M) % 2 * np.sqrt(2 / M))
        for guess in range(1, M, 2):
            new = np.empty_like(f)
            new[(np.arange(M) * guess) % M] = f
            same(new, f[:, (np.arange(M) * pow(guess, -1, M)) % M])
        # Include coherent cross terms. Average opposite shifts on the pair.
        a = state(M, M)
        projected = sum(np.roll(a, (-z, z), axis=(0, 1)) for z in range(M)) / M
        coeff = f.conj().T @ a @ f.conj()
        same(projected, f @ np.diag(np.diag(coeff)) @ f.T)
    print(
        "Odd-index preparation, rescaling and coherent equality projection: d = 1,...,6"
    )


def hadamard_matrix(N):
    h = np.array([[1.0]])
    while len(h) < N:
        h = np.block([[h, h], [h, -h]])
    return h / np.sqrt(N)


def count():
    # Simulate the zero tests on the full probe, using Walsh-Hadamard, not QFT.
    # For every unwanted candidate the amplitude at zero must vanish.
    cases = 0
    for d in range(1, 8):
        N = 1 << d
        H = hadamard_matrix(N)
        z = np.arange(N)
        answer = np.zeros((N, N // 2), dtype=int)
        for e0 in range(0, d, (d + 3) // 4):
            e = min(d, e0 + (d + 3) // 4)
            L, K = 1 << e, 1 << (e - e0)
            h = hadamard_matrix(L)
            # All possible probe states after the Hadamards.
            probestates = h @ fourier(L)
            same(np.abs(probestates[0]), np.eye(L)[0])
            same(h @ probestates, fourier(L))
            for w in range(N):
                for t in range(1, N, 2):
                    u = answer[w, t // 2]
                    vv = np.arange(K)
                    freq = t * (w - u - (vv << e0)) % L
                    flags = np.abs(probestates[0, freq]) > 0.5
                    assert flags.sum() == 1
                    answer[w, t // 2] += int(vv[flags][0]) << e0
                    cases += 1
                    probes = rng.integers(0, L, size=K)
                    # Compute sum of all probes from their column counts.
                    total = 0
                    for bit in range(e):
                        bits = (probes >> bit) & 1
                        c = int(bits.sum())
                        hit = (t * (c - np.arange(K + 1))) % N == 0
                        if K < N:
                            assert hit.sum() == 1 and hit[c]
                            total += int(np.argmax(hit)) << bit
                        else:
                            total += c << bit  # bounded base case
                    val = t * (w * total - ((u + (vv << e0)) * probes).sum())
                    assert (val - (probes * freq).sum()) % L == 0
        assert np.all(answer == np.arange(N)[:, None])
        # Explicit probe uncomputation, retaining all complex phases.
        for t in range(1, N, 2):
            for c in range(min(6, N)):
                kick = np.exp(2j * np.pi * z * t * c / N)
                probe = H @ (kick / np.sqrt(N))
                selected = np.zeros(N, complex)
                selected[0] = probe[0]
                same(np.conj(kick) * (H @ selected), np.full(N, (c == 0) / np.sqrt(N)))
                same(
                    np.conj(kick) * (H @ (probe - selected)),
                    np.full(N, (c != 0) / np.sqrt(N)),
                )
    print(
        f"Fourier tests for the Hamming weight: {cases} chunks, all weights and odd indices"
    )


def balanced_columns(m, r, d):
    """Independent reference sampler conditional on distinct keys in F.2."""
    assert r % d == 0 and m % r == 0
    width = d * m // r
    rows_per_perm = r // d
    columns = np.empty((m, d), dtype=np.int64)
    for i in range(d):
        columns[rng.permutation(m), i] = i * rows_per_perm + np.arange(m) // width
    assert np.all(np.bincount(columns.ravel(), minlength=r) == width)
    return columns


def apply_checks(columns, word, rows):
    # All entries and sums here are small enough to be exact float64 integers.
    return np.bincount(
        columns.ravel(), weights=np.repeat(word, columns.shape[1]), minlength=rows
    ).astype(np.int64)


def xor_decode(columns, parity, est):
    """Slow reference decoder. check_classical.py tests the incremental list."""
    est = est.copy()
    bad = (apply_checks(columns, est, len(parity)) & 1) ^ parity
    initial = bad.sum()
    while bad.any():
        counts = bad[columns].sum(axis=1)
        if 2 * counts.max() <= columns.shape[1]:
            break
        k = counts.argmax()
        est[k] ^= 1
        before = bad.sum()
        bad[columns[k]] ^= 1
        assert bad.sum() < before <= initial
    return est


def readout():
    # Finite examples of (F4). The angles enter only in the measurement simulator.
    q, ell, s = 9, 8, [1]
    while s[-1] < ell:
        s.append(min(1 << s[-1], ell))
    M, m0 = 1 << q, 1 << 14
    sizes = [m0 // a**2 for a in s]
    checks = [balanced_columns(m, r, 16) for m, r in zip(sizes, sizes[1:])]
    total = flips = 0
    for _ in range(5):
        labels = [rng.integers(M, size=m0)]
        for columns, rows in zip(checks, sizes[1:]):
            labels.append(apply_checks(columns, labels[-1], rows) % M)
        # Compare Fourier phases before and after the transposed sum circuit.
        y = [rng.integers(M, size=(m, 2 * k)) for m, k in zip(sizes, s)]
        dual = [v.sum(axis=1) % M for v in y]
        v = dual[-1].copy()
        for j in reversed(range(len(checks))):
            v = (dual[j] + v[checks[j]].sum(axis=1)) % M
        assert labels[0] @ v % M == sum(a @ b for a, b in zip(labels, dual)) % M
        low = [np.zeros(m, dtype=int) for m in sizes]
        for k in range(q):
            # X and Y outcomes have a fixed distribution. Two recovered bits select
            # the signed mean. Inject extra sign errors at each lower level.
            guess = []
            for t, u, sj in zip(labels, low, s):
                angle = np.pi * t / (1 << k)
                copies = 64 * sj
                px = np.clip((1 + np.cos(angle)) / 2, 0, 1)
                py = np.clip((1 + np.sin(angle)) / 2, 0, 1)
                mx = 2 * rng.binomial(copies, px) - copies
                my = 2 * rng.binomial(copies, py) - copies
                sector = (u << 2) >> k
                score = np.where(sector == 0, mx, np.where(sector == 3, -mx, my))
                guess.append((score < 0).astype(int))
            for j in reversed(range(len(checks))):
                idx = rng.choice(sizes[j], size=4 - j, replace=False)
                guess[j][idx] ^= 1
                flips += len(idx)
                carry = apply_checks(checks[j], low[j], sizes[j + 1]) >> k
                parity = (guess[j + 1] - carry) & 1
                guess[j] = xor_decode(checks[j], parity, guess[j])
            for j, b in enumerate(guess):
                low[j] += b << k
                assert np.array_equal(low[j], labels[j] % (1 << (k + 1)))
            total += len(guess)
    print(
        f"Multilevel decoding on lists of sizes {sizes}: {total} columns, {flips} injected errors"
    )


def prefix_add():
    # For the local combination test compute every dyadic interval first.
    # A child summary acts on its input carry by c -> G or (P and c).
    def compose(pairs):
        P = all(p for p, _ in pairs)
        G = any(
            g and all(p for p, _ in pairs[i + 1 :]) for i, (_, g) in enumerate(pairs)
        )
        return P, G

    def add(x, y, width):
        bits = [((x >> i) & 1, (y >> i) & 1) for i in range(width)]
        pairs = [(a ^ b, a & b) for a, b in bits]
        dyadic = {}
        for j in range(width.bit_length()):
            size = 1 << j
            for i in range(0, width - size + 1, size):
                dyadic[i, size] = compose(pairs[i : i + size])
        out = 0
        for k in range(width + 1):
            i, items = 0, []
            for j in reversed(range(k.bit_length())):
                if (k >> j) & 1:
                    items.append(dyadic[i, 1 << j])
                    i += 1 << j
            _, carry = compose(items)
            nxt = pairs[k][0] if k < width else 0
            out += (nxt ^ carry) << k
        return out

    pairs = 0
    for width in range(1, 8):
        for x, y in product(range(1 << width), repeat=2):
            assert add(x, y, width) == x + y
            pairs += 1
    for width in (9, 15, 16, 23, 55):
        for _ in range(120):
            x, y = map(int, rng.integers(1 << width, size=2))
            assert add(x, y, width) == x + y
            pairs += 1
    print(f"Prefix addition with the final carry retained: {pairs} input pairs")


def reduce_words():
    # Obtain two words from shifted counts by splitting into d-bit blocks.
    for _ in range(2500):
        s, q = map(int, rng.integers(1, (250, 50)))
        d = s.bit_length()
        x = list(map(int, rng.integers(1 << q, size=s)))
        c = [sum((v >> j) & 1 for v in x) for j in range(q)]
        shifted = [
            sum(((v >> i) & 1) << (j + i) for j, v in enumerate(c)) for i in range(d)
        ]
        a = b = 0
        for j in range(0, q + d, d):
            z = sum((v >> j) % (1 << d) for v in shifted)
            assert z < 1 << (2 * d)
            a |= (z % (1 << d)) << j
            b |= (z >> d) << (j + d)
        assert a + b == sum(x)
        assert (a + b) % (1 << q) == sum(x) % (1 << q)
    print("Reduction to two words, with and without truncation: 2500 sums")


def coherent_count():
    # A superposition of w, t, a reference, and a nonzero XOR target.
    # Enumerate all probe assignments and reconstruct the entire output
    # state, including probes, after uncomputation for a single chunk.
    for d, a, b in ((2, 0, 1), (3, 1, 1), (4, 2, 1), (4, 0, 2)):
        N, L, K = 1 << d, 1 << (a + b), 1 << b
        z = np.indices((L,) * K).reshape(K, -1)
        H = hadamard_matrix(L**K)
        initial = state(N, N // 2, K, 2)
        error = 0.0
        for w in range(N):
            low = w % (1 << a)
            charge = w * z.sum(axis=0) - (low + (np.arange(K) << a)) @ z
            for i, t in enumerate(range(1, N, 2)):
                phase = np.exp(2j * np.pi * t * charge / L)
                flag = np.bitwise_xor.reduce((z == 0) * np.arange(K)[:, None], axis=0)
                V = (H * phase) @ H
                target = initial[w, i]
                got = (
                    V[:, 0, None, None] * target[np.arange(K)[None, :] ^ flag[:, None]]
                )
                got = (V.conj().T @ got.reshape(L**K, -1)).reshape(L**K, K, 2)
                want = np.zeros_like(got)
                want[0] = target[np.arange(K) ^ ((w >> a) % K)]
                error += np.linalg.norm(got - want) ** 2
        assert np.sqrt(error) < 1e-10
    print(
        "Coherent counting with inverse, a reference and unknown odd index: 4 layouts"
    )


def chained_bell():
    """Contract two consecutive Choi gates with no intervening corrections."""
    n = 0
    for M in (2, 4):
        values = np.arange(M)
        f = fourier(M)
        psi = state(M, M, 2)
        # G_+ on (A,B) followed by G_- on (B,A). The ideal joint
        # channel is recovered after propagating both teleportation frames.
        out = sum_gate(sum_gate(psi, 1).swapaxes(0, 1), -1)
        bras = {
            (r, t): np.roll(np.diag(f[:, t].conj()), r, axis=1)
            for r, t in product(values, repeat=2)
        }
        gates = {}
        for sign in (-1, 1):
            choi = np.zeros((M,) * 4)
            for i, j in product(values, repeat=2):
                choi[i, j, i, (j + sign * i) % M] = 1 / M
            gates[sign] = choi
        # Contract the second set of Bell projections first. In the
        # implemented circuit all four bras are applied in one stage.
        records = product(values, repeat=8) if M == 2 else rng.integers(M, size=(72, 8))
        for r, t, s, u, v, h, w, k in records:
            network = np.einsum(
                "ijab,bx,ay,xycd->ijcd",
                gates[1],
                bras[v, h],
                bras[w, k],
                gates[-1],
                optimize=True,
            )
            got = np.einsum("ijcd,pi,qj,pql->cdl", network, bras[r, t], bras[s, u], psi)
            a1, c1, b1, d1 = r, -t + u, s + r, -u
            a2, c2, b2, d2 = b1 + v, d1 - h, a1 + w, c1 - k
            expected = frame(out, a2, c2 + d2, b2 - a2, d2)
            actual = got.ravel() * M**4
            same(abs(np.vdot(actual, expected.ravel())), 1)
            same(np.linalg.norm(actual), 1)
            n += 1
    print(f"Two-gate teleportation, later joins contracted first: {n} records")


def fanout():
    # Keep arbitrary targets and a reference in the input. Verify the
    # Kraus operator of every ZZ record followed by every X record.
    cases = 0
    for k in range(1, 6):
        N = 1 << k
        psi = state(2, N, 2)
        goal = psi.copy()
        goal[1] = goal[1, ::-1]
        h = hadamard_matrix(N)
        for record in range(N):
            # For each control bit there is just one computational string
            # with the requested relative parities in the appended pluses.
            prefix = 0
            x = record
            while x:
                prefix ^= x
                x <<= 1
                x %= N
            for final in range(N):
                y = np.zeros_like(psi)
                for b in (0, 1):
                    old = prefix ^ (b * (N - 1))
                    assert (old ^ ((old << 1) % N) ^ b) == record
                    new = old ^ prefix
                    sign = (-1) ** (b * final.bit_count())
                    y[b] = (
                        sign * h[final, new] * psi[b, np.arange(N) ^ new] / np.sqrt(N)
                    )
                same(N * y, goal)
                cases += 1
    print(f"Measurement-based fanout on entangled inputs: {cases} branches")


def rotations():
    cases = 0
    for digits, q in [(1, 3), (3, 2), (4, 4)]:
        D = 1 << q
        for n in (1, 9, 27, 42, 128):
            h = max(1, int(np.ceil(np.log2(n) ** 2)))
            for _ in range(25):
                # Include negative angles, a large identical group, and
                # arbitrary earlier classical records controlling the rest.
                x = rng.integers(2, size=n)
                theta = rng.uniform(-20, 20, n)
                theta[: n // 2] = theta[0]
                a = np.floor((theta / (2 * np.pi) % 1) * (D**digits)).astype(int)
                phase = 1.0 + 0j
                for j in range(1, digits + 1):
                    vals = a // (D ** (digits - j)) % D
                    slots = 0
                    for v in np.unique(vals):
                        group = x[vals == v]
                        for offset in range(0, len(group), h):
                            weight = int(group[offset : offset + h].sum())
                            for z in range(h.bit_length()):
                                if (weight >> z) & 1:
                                    phase *= np.exp(2j * np.pi * (1 << z) * v / D**j)
                            slots += 1
                    assert slots <= (n + h - 1) // h + D
                same(phase, np.exp(2j * np.pi * (x @ a) / (D**digits)))
                assert (
                    abs(phase - np.exp(1j * (x @ theta)))
                    <= 2 * np.pi * n / D**digits + 1e-10
                )
                cases += 1
    print(f"Grouping rounded phases by digit, including the slot bound: {cases} cases")


def clifford_frames():
    """Check all Pauli updates used in one-bit teleportation of the exterior Cliffords."""
    ident = np.eye(2)
    X = ident[::-1]
    Z = np.diag([1, -1])
    S = np.diag([1, 1j])
    H = hadamard_matrix(2)
    cx = np.eye(4)[[0, 1, 3, 2]]

    def pauli(a, b):
        return (X if a else ident) @ (Z if b else ident)

    def equivalent(A, B):
        # The scalar does not depend on the input or a reference.
        alpha = np.trace(B.conj().T @ A) / len(A)
        same(abs(alpha), 1)
        same(A, alpha * B)

    cases = 0
    for a, b in product((0, 1), repeat=2):
        equivalent(H @ pauli(a, b), pauli(b, a) @ H)
        equivalent(S @ pauli(a, b), pauli(a, a ^ b) @ S)
        cases += 2
        for c, d in product((0, 1), repeat=2):
            incoming = np.kron(pauli(a, b), pauli(c, d))
            outgoing = np.kron(pauli(a, b ^ d), pauli(a ^ c, d))
            equivalent(cx @ incoming, outgoing @ cx)
            cases += 1
    print(f"Pauli propagation through H, S and CNOT: {cases} input frames")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run these checks without -O or PYTHONOPTIMIZE.")
    bell()
    encoder()
    projected_odd_words()
    count()
    coherent_count()
    readout()
    prefix_add()
    reduce_words()
    clifford_frames()
    chained_bell()
    fanout()
    rotations()
