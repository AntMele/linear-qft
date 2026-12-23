"""Exhaustive small check of the weight of an uncomputed routing witness.

Four blocks receive one to three requests in total. The tree and counts use
14 fair bits, and the two layers of ports use another 12. Enumerate the two
registers separately, rejecting invalid counts before inspecting the ports.
The toy graphs only need to work on the sets reached in these examples.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


UP = ((0, 1), (1, 0), (0, 1), (1, 0))
DOWN = ((0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3), (2, 0), (3, 1))
TREE_BITS = 6 + 4 * 2
PORT_BITS = len(UP) + len(DOWN)


def decode_tree(bits):
    """Two bits per visited node and two per selected leaf."""
    counts = [0] * 4
    used = 2
    for parent in range(2):
        if not (bits >> parent) & 1:
            continue
        children = (bits >> (2 + 2 * parent)) & 3
        if not children:
            return None
        used += 2
        for child in range(2):
            if (children >> child) & 1:
                i = 2 * parent + child
                counts[i] = (bits >> (6 + 2 * i)) & 3
                if not counts[i]:
                    return None
                used += 2
    if 1 <= sum(counts) <= 3:
        return tuple(counts), used


def peel(graph, senders):
    """All senders with a unique neighbor retire in the same round."""
    active = set(senders)
    ports = {}
    rounds = 0
    while active:
        hits = Counter(v for i in active for v in graph[i])
        for i in active:
            for port, v in enumerate(graph[i]):
                if hits[v] == 1:
                    ports[i] = port
                    break
        assert active.intersection(ports)
        active.difference_update(ports)
        rounds += 1
    return ports, rounds


def route(graph, records, guesses, ports):
    out = {}
    for i, record in records.items():
        port = (guesses >> i) & 1
        if port != ports[i]:
            return None
        target = graph[i][port]
        assert target not in out
        out[target] = record
    return out


def port_counts(counts):
    # Each nonzero quotient is one. Give the odd copy the last rank.
    up = {i: i for i, c in enumerate(counts) if c >= 2}
    odd = {i: (i, c - 1) for i, c in enumerate(counts) if c % 2}
    up_ports, _ = peel(UP, up)
    accepted = Counter()
    for first in range(1 << len(UP)):
        upper = route(UP, up, first, up_ports)
        if upper is None:
            continue
        down = odd.copy()
        for slot, i in upper.items():
            for rank in (0, 1):
                down[4 + 2 * slot + rank] = (i, rank)
        down_ports, rounds = peel(DOWN, down)
        for last in range(1 << len(DOWN)):
            result = route(DOWN, down, last, down_ports)
            if result is not None:
                tags = tuple(sorted(result.values()))
                accepted[tags, len(up) + len(down), rounds] += 1
    return accepted


def check():
    trees = Counter()
    for bits in range(1 << TREE_BITS):
        decoded = decode_tree(bits)
        if decoded is not None:
            trees[decoded] += 1

    weights = {}
    rounds_seen = set()
    for (counts, tree_cost), tree_ways in trees.items():
        for (tags, port_cost, rounds), port_ways in port_counts(counts).items():
            assert tags not in weights
            rounds_seen.add(rounds)
            weights[tags] = (tree_cost + port_cost, tree_ways * port_ways)

    # Obtain the expected tags and number of charged bits independently
    # from the ordered requests. A valid routing always has h down senders.
    total_bits = TREE_BITS + PORT_BITS
    seen = set()
    checked = 0
    for h in (1, 2, 3):
        for requests in product(range(4), repeat=h):
            tags = tuple(sorted((i, requests[:j].count(i))
                                for j, i in enumerate(requests)))
            seen.add(tags)
            counts = Counter(requests)
            visited = 1 + len({i // 2 for i in requests})
            w = 2 * visited + 2 * len(counts) + sum(c // 2 for c in counts.values()) + h
            charged, ways = weights[tags]
            assert charged == w
            amplitude = Fraction(ways, 1 << total_bits)
            assert amplitude == Fraction(1, 1 << w)
            # An extra dyadic cutoff restores the same weight for every list.
            B = 2 + 5 * h + 3
            assert B - w >= 3
            assert amplitude * Fraction(7, 1 << (B - w)) == Fraction(7, 1 << B)
            checked += 1
    assert set(weights) == seen
    assert rounds_seen == {1, 2}
    print(f"Routing weights passed for {checked} ordered lists and {len(seen)} multiplicity patterns.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
