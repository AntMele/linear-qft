"""Finite checks for the classical controller in Appendix F of experimental V4.

Run with Python 3.10+ and no extra packages. The small test sizes exercise the
identities and the per-input work bounds. They do not measure asymptotic error
rates or prove the compiler theorem. Only assertions outside the controller
recompute a syndrome or compare the sampled order with an ordinary sort.
"""
from itertools import product
from math import cos, sin, pi, sqrt, comb
from random import Random


def radix(keys, m, digits):
    """Stable least-significant-digit sort, starting in index order."""
    bits = m.bit_length() - 1
    assert 1 << bits == m
    order = list(range(m))
    for j in range(digits):
        bucket = [[] for _ in range(m)]
        for i in order:
            bucket[(keys[i] >> (j * bits)) & (m - 1)].append(i)
        order = [i for b in bucket for i in b]
    return order


class Checks:
    def __init__(self, m, r, h, rng, ties=False):
        self.m, self.r, self.d = m, r, 8 * h
        assert r <= m and r % self.d == 0 and m % r == 0
        self.width = self.d * m // r
        self.rows = []
        self.cols = [[] for _ in range(m)]
        for _ in range(self.d):
            nkey = 2 * h * (m.bit_length() - 1)
            key = [0] * m if ties else [rng.getrandbits(nkey) for _ in range(m)]
            order = radix(key, m, 2 * h)
            assert order == sorted(range(m), key=lambda i: (key[i], i))
            for a in range(0, m, self.width):
                row = order[a : a + self.width]
                for i in row:
                    self.cols[i].append(len(self.rows))
                self.rows.append(row)
        assert len(self.rows) == r
        assert all(len(row) == self.width for row in self.rows)
        assert all(len(col) == self.d == len(set(col)) for col in self.cols)

    def apply(self, x):
        return [sum(x[i] for i in row) for row in self.rows]

    def transpose(self, y):
        return [sum(y[j] for j in col) for col in self.cols]

    def decode(self, noisy, target):
        residual = [(x ^ y) & 1 for x, y in zip(self.apply(noisy), target)]
        initial = remaining = sum(residual)
        count = self.transpose(residual)
        est = noisy[:]
        # A fixed array and its inverse map keep insertions and deletions constant time.
        eligible, pos = [-1] * self.m, [-1] * self.m
        size = 0

        def update(i):
            nonlocal size
            p = pos[i]
            if 2 * count[i] > self.d:
                if p == -1:
                    pos[i] = size
                    eligible[size] = i
                    size += 1
            elif p != -1:
                size -= 1
                last = eligible[size]
                if p < size:
                    eligible[p], pos[last] = last, p
                pos[i] = -1

        for i in range(self.m):
            update(i)
        visits = flips = 0
        while size:
            i = eligible[size - 1]
            assert 2 * count[i] > self.d
            before = remaining
            est[i] ^= 1
            flips += 1
            for j in self.cols[i]:
                delta = 1 - 2 * residual[j]
                residual[j] ^= 1
                remaining += delta
                for ii in self.rows[j]:
                    count[ii] += delta
                    update(ii)
                    visits += 1
            assert 0 <= remaining < before
        # Verification only. The algorithm need not certify success.
        assert residual == [(x ^ y) & 1 for x, y in zip(self.apply(est), target)]
        assert count == self.transpose(residual) and 2 * max(count) <= self.d
        assert remaining == sum(residual) and flips <= initial <= self.r
        assert visits == flips * self.d * self.width <= self.d**2 * self.m
        return est, flips, visits, remaining


def test_sign():
    """The first two fractional bits choose the sign even on the boundaries."""
    total, min_margin = 0, 1
    for k in range(15):
        for z in range(1 << (k + 1)):
            low = z & ((1 << k) - 1)
            quadrant = (low << 2) >> k
            angle = 2 * pi * z / (1 << (k + 1))
            mean = (cos(angle), sin(angle), sin(angle), -cos(angle))[quadrant]
            margin = mean * (-1 if (z >> k) & 1 else 1)
            assert margin >= 1 / sqrt(2) - 1e-14
            min_margin = min(min_margin, margin)
            total += 1
    print(f"Readout: {total} cases, minimum signed expectation {min_margin:.12f}.")


def test_sampling():
    """The exact without-replacement bound in the expansion proof."""
    tests = 0
    for m in [4, 8, 16, 32, 64]:
        for t in range(1, m + 1):
            for a in range(m + 1):
                assert comb(a, t) * m**t <= comb(m, t) * a**t
                tests += 1
    # Deliberately test all collisions and two-digit carries on four items.
    orders = 0
    for key in product([0, 1, 4, 5, 15], repeat=4):
        assert radix(key, 4, 2) == sorted(range(4), key=lambda i: (key[i], i))
        orders += 1
    print(f"Sampling: {tests} exact probability bounds and {orders} tied/untied sorts.")


def test_decoder(rng):
    # All parity targets on a small degenerate graph. No expansion assumed.
    checks = Checks(16, 8, 1, rng, ties=True)
    total = failures = longest = visits = 0
    for target in product([0, 1], repeat=8):
        _, flips, v, rem = checks.decode([0] * 16, target)
        total += 1
        failures += int(rem > 0)
        longest, visits = max(longest, flips), max(visits, v)
    for m, r, h in [(1024, 512, 2), (1024, 128, 2), (2048, 128, 4), (4096, 32, 2)]:
        for ties in [False, True]:
            checks = Checks(m, r, h, rng, ties)
            for _ in range(8):
                guess = [rng.getrandbits(1) for _ in range(m)]
                for target in [
                    [0] * r,
                    [1] * r,
                    [rng.getrandbits(1) for _ in range(r)],
                ]:
                    _, flips, v, rem = checks.decode(guess, target)
                    total += 1
                    failures += int(rem > 0)
                    longest, visits = max(longest, flips), max(visits, v)
    assert failures > 0 and visits > 0
    print(f"Unrestricted inputs: {total} runs, {failures} nonzero final syndromes.")
    print(f"All met flips <= r and update visits <= d^2 m. Max flips {longest}.")
    # For this instance, check expansion through size two by maximum overlap.
    checks = Checks(2048, 1024, 4, Random(3))
    for i, col in enumerate(checks.cols):
        overlap = [0] * checks.m
        for j in col:
            for ii in checks.rows[j]:
                if ii != i:
                    overlap[ii] += 1
        assert max(overlap) <= checks.d // 4
    for i in range(0, checks.m, 8):
        noisy = [0] * checks.m
        noisy[i] = 1
        assert checks.decode(noisy, [0] * checks.r)[0] == [0] * checks.m
    print(
        "Expansion checked through size 2 on 2048 columns. 256 singleton errors corrected."
    )


def test_hierarchy(rng):
    # Four levels, including the last step 4 -> 8 capped by ell=8.
    scale = [1, 2, 4, 8]
    m0, q = 8192, 9
    sizes = [m0 // (s * s) for s in scale]
    checks = [Checks(m, r, 2, rng) for m, r in zip(sizes, sizes[1:])]
    z = [[rng.getrandbits(q) for _ in range(m0)]]
    mask = (1 << q) - 1
    for g in checks:
        z.append([v & mask for v in g.apply(z[-1])])

    # The transpose uses d values per index regardless of how wide the rows are.
    y = [
        [sum(rng.getrandbits(q) for _ in range(2 * s)) & mask for _ in range(m)]
        for s, m in zip(scale, sizes)
    ]
    adj = y[-1]
    for j in reversed(range(len(checks))):
        adj = [(a + b) & mask for a, b in zip(y[j], checks[j].transpose(adj))]
    lhs = sum(a * b for xx, yy in zip(z, y) for a, b in zip(xx, yy))
    rhs = sum(a * b for a, b in zip(z[0], adj))
    assert (lhs - rhs) & mask == 0

    # Inject errors in the signs, then use only the estimates and recovered bits.
    low = [[0] * m for m in sizes]
    flips = total_errors = 0
    for k in range(q):
        est = [[(value >> k) & 1 for value in zz] for zz in z]
        for j in range(len(checks)):
            ne = [5, 2, 1][j]
            total_errors += ne
            for i in rng.sample(range(sizes[j]), ne):
                est[j][i] ^= 1
        for j in reversed(range(len(checks))):
            g = checks[j]
            carry = [x >> k for x in g.apply(low[j])]
            parity = [(b - c) & 1 for b, c in zip(est[j + 1], carry)]
            est[j], steps, _, rem = g.decode(est[j], parity)
            assert rem == 0
            flips += steps
        for j in range(len(low)):
            low[j] = [a + (b << k) for a, b in zip(low[j], est[j])]
            assert low[j] == [v & ((1 << (k + 1)) - 1) for v in z[j]]
    assert z == low
    print(f"Transpose and carry recovery: {sizes} words of {q} bits.")
    print(
        f"Corrected {total_errors} injected errors with {flips} flips, all levels recovered."
    )


def test_frontend():
    # A two-input truth table has an algebraic normal form of degree at most two.
    # H diag((-1)^(z f(x,y))) H copies f into the target by XOR.
    cases = 0
    for a, b, c, d in product([0, 1], repeat=4):
        for x, y, start in product([0, 1], repeat=3):
            f = (a, b, c, d)[2 * x + y]
            p = a ^ ((a ^ c) * x) ^ ((a ^ b) * y) ^ ((a ^ b ^ c ^ d) * x * y)
            for out in (0, 1):
                amplitude = sum((-1) ** (z * (start + p + out)) for z in (0, 1)) / 2
                assert amplitude == int(out == start ^ f)
            cases += 1
    print(f"Boolean gate encoding: {cases} cases, both output amplitudes checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run these checks without -O or PYTHONOPTIMIZE.")
    gen = Random(20261225)
    test_sign()
    test_sampling()
    test_decoder(gen)
    test_hierarchy(gen)
    test_frontend()
    print("All finite checks for the classical controller passed.")
