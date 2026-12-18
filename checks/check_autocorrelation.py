"""Check the quadratic error reduction from autocorrelation and amplification.

Requires Python 3 and NumPy. These tests are small independent calculations.
They do not construct the full asymptotic circuit or prove error exponents.
"""
import numpy as np


def local_amplification():
    rng = np.random.default_rng(411)
    maximum = 0.0
    count = 0
    for s in range(1, 7):
        m = 1 << s
        vals = np.arange(m)
        ideal = np.exp(2j * np.pi * (np.outer(vals, vals) % m) / m)
        for t in (0.18, 0.06, 0.01, 0.002, 0.0001):
            # Include complex errors biased in a y-dependent direction.
            f = (1 - t * rng.random((m, m))) * np.exp(1j * t * rng.normal(size=(m, m)))
            for _ in range(2):
                eps = np.max(np.abs(f - 1))
                if eps < 1.0e-7:
                    break
                c = ideal * f
                corr = np.array(
                    [
                        np.mean(np.roll(c, -x, axis=0) * c.conj(), axis=0)
                        for x in range(m)
                    ]
                )
                r = corr * ideal.conj()
                assert np.max(np.abs(r - abs(f.mean(axis=0)) ** 2)) < eps**2 + 2.0e-14
                out = corr * (3 - abs(corr) ** 2) / 2
                f = out * ideal.conj()
                maximum = max(maximum, np.max(abs(f - 1)) / eps**2)
                assert np.max(abs(f - 1)) <= 9 * eps**2 + 2.0e-14
                count += 1
    return count, float(maximum)


if __name__ == "__main__":
    print(
        "Autocorrelation trials and largest squared-error ratio (bound 9)",
        local_amplification(),
    )
