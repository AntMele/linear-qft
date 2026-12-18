"""Small independent checks for the signed projection in Section IX and Appendix E.
Tests identities, not the full gate list or its asymptotic complexity.
"""
import cmath
from itertools import product
from math import prod, tau


def vec(n, q):
    return product(range(q), repeat=n)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def shifts():
    X, Y = (1, 0, 1, 0, 0), (0, 1, 1, 0, 0)
    K = (
        (0, 1, 3, 2, 1),
        (0, 2, 1, 3, 0),
        (1, 3, 1, 2, 1),
        (2, 0, 2, 3, 0),
        (0, 0, 0, 1, 2),
    )
    L = [[a - b for a, b in zip(row, col)] for row, col in zip(K, zip(*K))]
    count = 0
    for r in vec(5, 4):
        for x, y in vec(2, 4):
            a, b = x + dot(X, r), y + dot(Y, r)
            z = [b * u + x * v + dot(row, r) for u, v, row in zip(X, Y, L)]
            assert (a * b - dot(r, z) - x * y) % 4 == 0
            count += 1
    print(count, "exact phase identities")
    count = 0
    for i in range(6):
        for u, v in vec(2, 4):
            c = [0] * 5
            d = [0] * 5
            if i:
                c[i - 1], d[i - 1], u, v = u, v, 0, 0
            coeff = [
                u * a + (v + dot(d, X)) * b - g + dot(col, d)
                for a, b, g, col in zip(X, Y, c, zip(*L))
            ]
            hist = [0] * 4
            for r in vec(5, 4):
                z = [dot(Y, r) * a + dot(row, r) for a, row in zip(X, L)]
                h = (u * dot(X, r) + v * dot(Y, r) - dot(c, r) + dot(d, z)) % 4
                assert h == dot(coeff, r) % 4
                hist[h] += 1
            assert (hist[0] - hist[2], hist[1] - hist[3]) == (
                4**5 * int(all(x % 4 == 0 for x in coeff)),
                0,
            )
            count += 1
    print(count, "character sums over 1024 masks")


def pivots():
    # Three cyclic groups, b=2. The encoder has rows x,y,x+y.
    count = 0
    for ell in vec(6, 2):
        if not any(ell):
            continue
        i = next(i for i in range(3) if any(ell[2 * i : 2 * i + 2]))
        a, b = ell[2 * i : 2 * i + 2]
        row = 2 * ((i + 1) % 3) + 1
        pivot = 3 * i + (a, b, a ^ b).index(1)

        def selected(w):
            K = [[0] * 6 for _ in range(6)]
            for j in range(3):
                a, b, c = w[3 * j : 3 * j + 3]
                K[2 * ((j + 1) % 3) + 1][2 * j : 2 * j + 2] = a ^ c, b ^ c
            return (dot(ell, K[row]) - dot(ell, list(zip(*K))[row])) % 2

        for others in vec(8, 2):
            w = list(others)
            w.insert(pivot, 0)
            old = selected(w)
            for bit in (0, 1):
                w[pivot] = old ^ bit
                assert selected(w) == bit
                count += 1
    print(count, "prescribed pivot outcomes")


def threshold():
    # E repeats each symbol three times, so its binary distance is 3.
    # A_i is computed by the signed subgroup average. Evaluate all
    # I-A terms up to t=1, including the sign of the subtraction.
    count = 0
    s = 3
    q = 2**s
    for j in range(s):
        g = 2 ** (j + 1)
        subgroup = range(0, q, q // g)
        avg = [
            sum(cmath.exp(1j * tau * z * h / q) for z in subgroup) / g for h in range(g)
        ]
        assert max(abs(v - (h == 0)) for h, v in enumerate(avg)) < 1e-12
        for ell in vec(2, 2):
            if not any(ell):
                continue
            target = [(2**j) * a for a in ell]
            for d in vec(2, q):
                residual = [(x - y) % g for x, y in zip(d, target) for _ in range(3)]
                wanted = not any(residual)
                for i, err in [(0, 0)] + list(product(range(6), range(1, g))):
                    slots = [
                        avg[(r + err * (u == i)) % g] for u, r in enumerate(residual)
                    ]
                    value = prod(slots)
                    value += sum(
                        (1 - slots[l]) * prod(slots[:l] + slots[l + 1 :])
                        for l in range(6)
                    )
                    assert abs(value - wanted) < 1e-11
                    count += 1
    print(count, "signed projection cases, including all single-coordinate changes")


def corrected_average():
    """Direct coherent averaging with the three residuals of Section VIII."""
    from math import sqrt
    import numpy as np

    def phase(turns):
        return np.exp(1j * tau * (turns % 1))

    for nwords in [2, 4]:
        m, l = 4, 2
        n = m**nwords
        index = np.arange(n)
        x = np.array(list(vec(nwords, m)))
        y = x[:, ::-1]
        near = y @ x.T / m + y[:, :-1] @ (x[:, 1:] // l).T / (m * l)
        tail = y[:, :-1] @ (x[:, 1:] % l).T / (m * m)
        for i in range(nwords):
            for j in range(i + 2, nwords):
                tail += np.outer(y[:, i], x[:, j]) / m ** (j - i + 1)
        V = phase(near) / sqrt(n)
        F = phase(np.outer(index, index) / n) / sqrt(n)
        assert np.max(abs(F - V * phase(tail))) < 1e-13
        # Apply the two layers to every basis column, omitting transitions
        # with changed high bits. Data are still in input word order.
        f = phase(np.outer(np.arange(m), np.arange(m)) / m) / sqrt(m)
        U = np.eye(n, dtype=complex)
        for parity in [0, 1]:
            for i in range(parity, nwords - 1, 2):
                flip = np.kron(
                    np.eye(m**i), np.kron(f, np.eye(m ** (nwords - i - 1)))
                )
                v = phase(x[:, i] * (x[:, i + 1] // l) / (m * l))
                B = flip.conj().T @ (v[:, None] * flip)
                if i >= 2 and parity == 0:
                    B *= x[:, i, None] // l == x[None, :, i] // l
                U = B @ U
        final = f
        for _ in range(nwords - 1):
            final = np.kron(final, f)
        permutation = y @ (m ** np.arange(nwords - 1, -1, -1))
        A = (final @ U)[permutation]
        tr_overlap = np.vdot(V, A) / n
        err = 0.0
        negative = 0.0
        sample = range(n) if n == 16 else [0, 1, 7, 31, 96, 177, 255]
        for col, row in product(sample, repeat=2):
            u, v = (index + col) % n, (row - index) % n
            data = A[np.ix_(v, u)]
            phi = near[:, col, None] - near[v, :]
            correct = tail[np.ix_(v, u)] + tail[:, col, None] - tail[v, :]
            block = np.mean(phase(phi + correct) * data)
            wrong = np.mean(phase(phi + correct + 2 * tail[v, :]) * data)
            err = max(err, abs(block - tr_overlap * F[row, col]))
            negative = max(negative, abs(block - wrong))
        assert err < 1e-13 and negative > 1e-5
        print(
            f"{nwords} words, complete shift sums on {len(sample)**2} entries, error {err:.3g}, wrong sign {negative:.3g}"
        )


if __name__ == "__main__":
    shifts()
    pivots()
    threshold()
    corrected_average()
