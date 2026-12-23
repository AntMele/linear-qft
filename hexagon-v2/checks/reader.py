"""Tests for the coherent reader, erasure, input shift and window rounding.\n\nCheck the first-error probability, coherent erasure and encoder carries.
The asymptotic guarantee for the manuscript's code is not tested here.
"""
from itertools import product

import numpy as np


def phase(turns):
    return np.exp(2j * np.pi * (np.asarray(turns) % 1))


def qft(n):
    v = np.arange(n)
    return phase(np.outer(v, v) / n) / np.sqrt(n)


def hadamard(a, bit, axis):
    n = a.shape[axis]
    labels = np.arange(n)
    sign = (1 - 2 * ((labels & bit) != 0)).reshape(
        [n if i == axis else 1 for i in range(a.ndim)]
    )
    return (np.take(a, labels & ~bit, axis=axis)
            + sign * np.take(a, labels | bit, axis=axis)) / np.sqrt(2)


def truncated_angle(lo, j, w):
    """High w fractional bits of lo/2**(j+1) for lo < 2**j."""
    return ((lo << w) >> (j + 1)) / (1 << w)


def plane_error(t, j, w):
    lo = t % (1 << j)
    residual = lo / (1 << (j + 1)) - truncated_angle(lo, j, w)
    return np.sin(np.pi * residual) ** 2


def check_one_qubit():
    count = 0
    for p in range(1, 13):
        t = np.arange(1 << p)
        for j in range(p):
            lo = t % (1 << j)
            b = (t >> j) & 1
            q = phase(t / (1 << (j + 1)))
            for w in range(1, p + 1):
                rotated = q * phase(-truncated_angle(lo, j, w))
                wrong = (1 - (1 - 2 * b) * rotated) / 2
                predicted = plane_error(t, j, w)
                assert np.max(abs(abs(wrong) ** 2 - predicted)) < 1e-12
                assert np.max(predicted) <= np.pi**2 * 4.0 ** (-w)
                count += len(t)
    return count


def erasure(p, w):
    """Coherent simulation for the code t -> (t,t,t) on every input."""
    m = 1 << p
    f = qft(m)
    a, y, b, c, d = np.ogrid[:m, :m, :m, :m, :m]
    shift = b + c + d
    received = np.indices((m, m, m), dtype=int)
    # Retain every outcome. The lower decoded bits alone control
    # each rotation on an as yet unread Fourier qubit.
    estimate = np.zeros((m,) * 3, dtype=int)
    steps = []
    for j in range(p):
        bit = 1 << (p - 1 - j)
        ones = ((received & bit) != 0).sum(axis=0)
        angle = truncated_angle(estimate, j, w)
        steps.append((bit, phase(-ones * angle)))
        estimate += (ones >= 2).astype(int) << j

    diff, comp, success = [], [], []
    for t in range(m):
        state = np.zeros((m,) * 5, complex)
        state[t] = f[:, t, None, None, None] / np.sqrt(m**3)
        # Three modular subtractions copy the Fourier label.
        state = state[a, (y + shift) % m, b, c, d]
        correct = 1.0
        for j, (bit, rotation) in enumerate(steps):
            state *= rotation
            for ax in (2, 3, 4):
                state = hadamard(state, bit, ax)
            # Conditional on all earlier decoded bits being correct,
            # the repetition code fails iff at least two votes are wrong.
            e = plane_error(t, j, w)
            correct *= 1 - (3 * e**2 * (1 - e) + e**3)
            mask = (1 << (j + 1)) - 1
            kept = (estimate & mask) == (t & mask)
            mass = np.sum(abs(state) ** 2 * kept)
            assert abs(mass - correct) < 1e-12
        success.append(correct)
        state = state[a ^ estimate, y, b, c, d]
        for bit, rotation in reversed(steps):
            for ax in (4, 3, 2):
                state = hadamard(state, bit, ax)
            state *= rotation.conj()
        state = state[a, (y - shift) % m, b, c, d]
        comp.append(state[0].sum(axis=(1, 2, 3)) / np.sqrt(m**3))
        state[0] -= f[:, t, None, None, None] / np.sqrt(m**3)
        diff.append(state.ravel())
    success = np.array(success)
    D = np.stack(diff, axis=1)
    block = np.stack(comp, axis=1)
    gram = np.array([[np.sum(x.conj() * y) for y in D.T] for x in D.T])
    expected = 2 * np.diag(1 - success)
    err = max(np.max(abs(gram - expected)), np.max(abs(block - f * success)))
    assert err < 1e-12
    if w >= p:
        assert np.min(success) == 1
    elif p >= 2:
        assert np.min(success) < 1
    return err


def lifted_carries():
    """Check the code (x,y,x+y,x+y,x) with one error or none per plane."""
    size = 0
    rng = np.random.default_rng(180912)
    seen_carry = False
    code = np.array([[a, b, a ^ b, a ^ b, a] for a, b in product((0, 1), repeat=2)])
    for p in (2, 3, 5, 8, 15):
        m = 1 << p
        n = 4000
        x, y = rng.integers(0, m, size=(2, n))
        enc = np.array([x, y, x + y, x + y, x]) % m
        low = np.zeros_like(enc)
        carry = np.zeros(n, dtype=int)
        for j in range(p):
            assert np.array_equal(low, enc % (1 << j))
            true = (enc >> j) & 1
            error = np.arange(5)[:, None] == rng.integers(0, 6, size=n)
            received = true ^ error
            received[2:4] ^= carry
            dist = (received.T[:, None, :] != code[None, :, :]).sum(axis=2)
            assert dist.min(axis=1).max() <= 1
            bits = code[np.argmin(dist, axis=1)].T
            total = bits[0] + bits[1] + carry
            bits[2:4] = total & 1
            carry = total >> 1
            seen_carry |= bool(carry.any())
            low += bits << j
        assert np.array_equal(low, enc)
        size += n
    assert seen_carry
    return size


def windows():
    # Directly partition the Fourier output. Check both shifted copies,
    # including the bottom padded digit and the dropped top digit.
    worst=0
    count=0
    for q,k in [(1,3),(2,2),(3,1),(4,1)]:
        r=2**q
        m=r*r
        n=m**k
        for t in range(n):
            for shift in range(2):
                full=phase(np.arange(n)*((t*r**shift)%n)/n)/np.sqrt(n)
                fact=np.array([1.])
                for i in range(k):
                    j=2*i+1-shift
                    hi=(t//r**j)%r
                    lo=(t//r**(j-1))%r if j else 0
                    frac=(t%r**(j-1))/r**(j-1) if j>=2 else 0.
                    theta=r*hi+lo+frac
                    piece=phase(np.arange(m)*theta/m)/r
                    fact=np.kron(fact,piece)
                    prob=abs(np.fft.fft(piece)/r)**2
                    distance=abs((np.arange(m)-theta+m/2)%m-m/2)
                    assert abs(prob.sum()-1)<1e-12
                    assert np.max(prob*(2*distance)**2)<1.00000000001
                    assert prob[distance>r/8].sum()<=10/r
                    if r>=4:
                        guess=(np.arange(m)-lo+r//2)//r%r
                        assert (guess[distance<=r/8]==hi).all()
                    count+=1
                worst=max(worst,np.max(abs(fact-full)))
    assert worst<1e-12
    print('Window labels:',count,'largest tensor discrepancy:',format(worst,'.3g'))


def shift():
    # Retain the full conditional zero-block matrix for every shift.
    rng=np.random.default_rng(49504)
    for n in (2,4,8,16,32):
        p=rng.uniform(.77,.96,size=n)
        F=qft(n)
        x=np.arange(n)
        block=sum(phase(-a*x[:,None]/n)*F[:,(x+a)%n]*p[(x+a)%n] for a in x)/n
        assert np.max(abs(block-F*p.mean()))<1e-13
        A=block/(2*p.mean())
        lifted=3*A-4*A@A.conj().T@A
        assert np.max(abs(lifted-F))<1e-12
    print('One input shift and normalization: passed')


if __name__=='__main__':
    print("Conditional bit probabilities:", check_one_qubit())
    err=max(erasure(p,w) for p in (1,2,3) for w in range(1,p+1))
    print("Erasure, worst numerical discrepancy:", format(err, ".3g"))
    print("Lifted-encoder carry trials:", lifted_carries())
    windows()
    shift()
