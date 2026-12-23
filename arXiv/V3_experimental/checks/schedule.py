"""Exhaustive small tests for the time, stock and depth arguments in Appendix E.

The first two tests count equiprobable bit strings using integer arithmetic.
The schedule tests also cover biased outcomes, for which only cost is bounded.
"""
from collections import Counter
from itertools import product
from math import ceil, comb
from random import Random


def potential_requests():
    # Up to five potential requests with three bits each. Make the next request
    # only if the previous injection failed on its first attempt.
    K, levels = 5, 3
    first_fail = made_two = 0
    demand = [Counter() for _ in range(levels)]
    for sequences in product(range(2**levels), repeat=K):
        made = 1
        while made < K and sequences[made - 1] & 1:
            made += 1
        if made >= 2:
            made_two += 1
            first_fail += sequences[0] & 1
        for ell in range(levels):
            mask = (1 << ell) - 1
            used = sum((x & mask) == mask for x in sequences[:made])
            padded = sum((x & mask) == mask for x in sequences)
            assert used <= padded
            demand[ell][padded] += 1
    assert first_fail == made_two == 2 ** (levels * K - 1)
    for ell, counts in enumerate(demand):
        for x in range(K + 1):
            # Binomial(K, 2^-ell) as a count on the common sample space.
            expected = (
                comb(K, x) * (2**ell - 1) ** (K - x) * 2 ** ((levels - ell) * K)
            )
            assert counts[x] == expected
        for h in range(1, 8):
            k = ceil(2 * K / 2**ell) + h
            tail = sum(counts[x] for x in range(k + 1, K + 1))
            assert tail * (2**h) <= 2 ** (levels * K)
    print(
        "Potential requests:",
        2 ** (K * levels),
        "outcome tables. Conditional bias and all padded binomial counts verified.",
    )


def register_deadlines():
    tests = 0
    for h in range(1, 5):
        limit = 4 * h
        # The remaining correction is the identity even after all six failures.
        trials_per_request = 6
        late = 0
        for word in range(1 << limit):
            done = consecutive = 0
            for j in range(limit):
                outcome = (word >> j) & 1
                consecutive += 1
                if outcome == 0 or consecutive == trials_per_request:
                    done += 1
                    consecutive = 0
                if done == h:
                    break
            if done < h:
                assert limit - word.bit_count() < h
                late += 1
            tests += 1
        # Compare exactly to the binomial tail and Markov bound in (E12).
        tail = sum(comb(limit, j) for j in range(h))
        assert late <= tail
        assert tail * 4**limit <= (2**limit) * (2**h) * 3**limit
    print("Register deadlines:", tests, "fair-bit streams. Both bounds verified.")


def schedule(q, p, g, r, h, mode):
    D = 2**q
    K = ceil(g / D) + D
    caps = [ceil(2 * K / 2**ell) + h for ell in range(q * r)]
    # Separate groups for t and a-t and for each digit position.
    total = r * (3 * D - 1) * sum(caps)
    count = Counter()
    used = Counter()
    rng = Random(1703)
    # A fully adaptive digit, chosen when a register can make its next request.
    def next_pair(lane, j, history):
        a = (history ^ lane ^ j) % D
        t = count[j, a] % D
        count[j, a] += 1
        return (j, 0, t), (j, 1, a - t)

    # (data wire, previous bits, request number, current level, pair of angles)
    lanes = [(w, 0, 0, 0, None) for w in range(g // p)]
    injections = Counter()
    reads = Counter()
    status = "complete"
    depth = attempts = 0
    while lanes:
        active = []
        ids = set()
        for lane, history, request, ell, pair in lanes:
            if request == (reads[lane] + 1) * 2 * r:
                # This lane spends the two layers on H and a readout while
                # other lanes may still be injecting. Record the new bit.
                reads[lane] += 1
                history = ((history << 1) + rng.getrandbits(1)) % (D**r)
                if reads[lane] < p:
                    active.append((lane, history, request, ell, pair))
                continue
            if injections[lane] == 4 * h:
                status = "deadline"
                break
            if request % 2 == 0 and ell == 0:
                pair = next_pair(lane, (request // 2) % r, history)
            group = pair[request % 2]
            key = group, ell
            if used[key] == caps[ell]:
                status = "depleted"
                break
            # One fresh, disjoint rotation qubit per attempt.
            addr = (key, used[key])
            assert addr not in ids
            ids.add(addr)
            used[key] += 1
            assert used[group, 0] <= K
            attempts += 1
            injections[lane] += 1
            failure = {
                "zeros": 0,
                "ones": 1,
                "fair": rng.getrandbits(1),
                "mixed": int(lane % 7 == 0),
            }[mode]
            history = ((history << 1) + failure) % (D**r)
            ell += 1
            if not failure or ell == q * r:
                ell = 0
                request += 1
            active.append((lane, history, request, ell, pair))
        depth += 2
        if status != "complete":
            break
        lanes = active
    assert depth <= 2 * (4 * h + p)
    assert max(injections.values()) <= 4 * h
    assert all(v <= p for v in reads.values())
    if status == "complete":
        assert sum(reads.values()) == p * (g // p)
    assert attempts == sum(used.values()) <= total
    assert all(v <= caps[ell] for (_, ell), v in used.items())
    return status


def schedules():
    statuses = Counter()
    for q in range(1, 8):
        for p in (1, 2 * q + 1):
            for r in (1, 2, 4):
                for mode in ("zeros", "ones", "fair", "mixed"):
                    statuses[schedule(q, p, max(4**q, p), r, 2 * r * p, mode)] += 1
    assert set(statuses) == {"complete", "deadline", "depleted"}
    print(
        "Parallel schedules:",
        sum(statuses.values()),
        "including",
        str(dict(statuses)) + ". No cap exceeded.",
    )


def weights():
    rng = Random(829)
    for k in range(1, 1025):
        numbers = [rng.getrandbits(1) for _ in range(k)]
        target = sum(numbers)
        stage = cost = 0
        while len(numbers) > 2:
            n = len(numbers)
            triple_count = n // 3
            new = numbers[3 * triple_count :]
            for row in range(triple_count):
                a, b, c = numbers[3 * row : 3 * row + 3]
                new.append(a ^ b ^ c)
                new.append(((a & b) | (b & c) | (a & c)) << 1)
            numbers = new
            cost += triple_count * (stage + 1)
            stage += 1
            assert sum(numbers) == target
            assert max(numbers) < 2 ** (stage + 1)
            assert (len(numbers) - 2) * 3**stage <= k * 2**stage
        assert cost <= 3 * k
    print(
        "Parallel Hamming weight: 1 to 1024 inputs. Sum, widths, compression and total bit work verified."
    )


def gradient_windows():
    """Compare two-word reads to exact truncation, including negative gradients."""
    rng = Random(461)
    cases = 0
    for n in (*range(1, 13), 61, 128, 257, 1024):
        labels = (range(-(1 << n), 1 << n) if n < 9 else
                  [0, -1, 1, -(1 << n), *(rng.getrandbits(n) for _ in range(8))])
        for width in (1, 3, 5, 8, 11, 16, 25):
            mask = (1 << width) - 1
            for a in labels:
                # Pad the low end to handle the last qubits of the gradient.
                value = (a % (1 << n)) << width
                words = [(value >> i) & mask for i in range(0, n + 2 * width, width)]
                for j in range(n):
                    word, offset = divmod(n - j, width)
                    window = (words[word] | (words[word + 1] << width)) >> offset
                    exact = ((a << width) // (1 << (n - j))) % (1 << width)
                    assert window & mask == exact
                    cases += 1
    print("Signed phase gradients:", cases, "two-word reads matched exact truncation.")


if __name__ == "__main__":
    potential_requests()
    register_deadlines()
    schedules()
    weights()
    gradient_windows()
