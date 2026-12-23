"""Checks of the block circuit, gate identities, padding and normalization."""
import numpy as np


def ft(n):
    v = np.arange(n)
    return np.exp(2j * np.pi * ((v[:, None] * v[None, :]) % n) / n) / np.sqrt(n)


def apply(state, matrix, axis, count=1):
    old = state.shape
    trans = np.moveaxis(state, list(range(axis, axis + count)), list(range(count)))
    data = matrix @ trans.reshape(matrix.shape[1], -1)
    return np.moveaxis(
        data.reshape(trans.shape), list(range(count)), list(range(axis, axis + count))
    ).reshape(old)


def compare(n, b):
    N = 1 << n
    dims = [1 << min(b, n - i) for i in range(0, n, b)]
    L = len(dims)
    natural = np.eye(N, dtype=complex).reshape(*dims, N)
    # Full matrix for the truncated circuit using the explicit interword phase.
    for i, d in enumerate(dims):
        natural = apply(natural, ft(d), i)
        if i + 1 < L:
            q = dims[i + 1]
            phase = np.exp(2j * np.pi * np.outer(np.arange(d), np.arange(q)) / (d * q))
            natural *= phase.reshape((1,) * i + (d, q) + (1,) * (L - i - 1))
    perm=list(reversed(range(L)))+[L]
    ans=natural.transpose(perm).reshape(N,N)
    err=np.max(abs(ans-ft(N)))
    dist=np.linalg.norm(ans-ft(N),ord=2)
    assert dist<=2*np.pi*max(0,L-2)*2**(-b)+2.e-12
    if L<=2:
        assert err<1.e-12
    return err


def block():
    ncases=0
    for n in range(1,9):
        for b in range(1,n+3):
            compare(n,b)
            ncases+=1
    print('Block truncation:',ncases,'widths')
    for s in range(1,10):
        F=ft(2**s)
        for a in range(1,s+1):
            t=2**(s-a)
            assert np.max(abs(F[:,::t]-np.tile(ft(2**a),(t,1))/np.sqrt(t)))<1e-12
    print('Padding: 45 widths')


def normalized():
    rng=np.random.default_rng(1263)
    for d in (1,2,3,4,8):
        n=4*d
        U=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
        R=np.diag([-1]*d+[1]*(n-d))
        V=-U@R@U.conj().T@R@U
        A=U[:d,:d]
        assert np.max(abs(V[:d,:d]-3*A+4*A@A.conj().T@A))<1.e-12
    print('Cubic amplification checked on five independent unitaries')


def control():
    H=ft(2)
    T=np.diag([1,np.exp(1j*np.pi/4)])
    U=T@T@H@T@H
    Z=np.diag([1,-1])
    assert np.max(abs(U@Z@U.conj().T-H))<1e-14
    for w in range(1,7):
        a,b=np.arange(1<<w),np.arange(1<<w)[:,None]
        psi=np.exp(2j*np.pi*a/(1<<w))/np.sqrt(1<<w)
        got=psi[(a+b)%(1<<w)]
        assert np.max(abs(got-psi*np.exp(2j*np.pi*b/(1<<w))))<1e-13
    print("Controlled Hadamard and six phase registers passed")


def lower():
    for n in range(4,16):
        t=np.arange(1<<n)
        v=np.exp(2j*np.pi*t/16)/np.sqrt(1<<n)
        assert abs(np.vdot(v,v[t^1])-np.cos(np.pi/8))<1e-12
    print("Precision witness checked on twelve input lengths")


if __name__=="__main__":
    block()
    control()
    lower()
    normalized()
