"""Small exact checks of the overlapping-word circuit, including all offsets.

Build the input and output permutations explicitly, apply local FFTs and the
mixed phase, then compare with the target transform constructed independently.
Use NumPy's inverse FFT, which has the positive exponent.  The integer checks
test the phase congruence without rounding any root of unity.
"""
import numpy as np
from itertools import product


def phase(u):
    return np.exp(2j*np.pi*u)


def grid(m, l, r):
    # Positive labels index the arrays. Only the arithmetic uses signed k.
    z = np.indices((m*l,)*(r-1)+(m,)).reshape(r, -1)
    w = z % m
    k = (z[:-1]//m+l//2) % l-l//2
    word = np.array([m**i for i in range(r)])
    y = (word @ w + word[1:] @ k) % m**r
    out = (y, *(k % l))
    assert np.unique(np.ravel_multi_index(out, (m**r,)+(l,)*(r-1))).size == y.size
    return z, w, k, out


def column(x, d, m, l, r, plan, *, fault='', exact_check=False):
    n = m**r
    shift = np.array([m**(r-1-i) for i in range(r)])
    words = (x//shift) % m
    a = words[1:]//(m//l)
    s = np.r_[words[:-1]*l+d, words[-1]]
    for i in range(r-1):
        prefix = s[i+1]//(m if i<r-2 else (m//l))
        assert prefix == a[i]
        s[i] = (s[i]+prefix) % (m*l)
        if fault == 'carry':
            s[i] = words[i]*l + s[i] % l
    z,w,k,out = plan
    # Compute b as an exact numerator divided by n. All phases have common
    # denominator n*m*l. Reference uses only input and final indices.
    b = ((x*l) % shift[:-1])*(n//shift[:-1])
    residual = ((b - d*n) @ w[:-1]+m*(b @ k))
    if fault == 'tail':
        residual -= (b @ w[:-1]+m*(b @ k))
    if fault == 'offset':
        residual += n*(d @ w[:-1])
    if fault == 'sign':
        residual += m*(b @ ((k % l)-k))
    denom = n*m*l
    if exact_check:
        local = n*(s[:-1] @ z[:-1] + l*s[-1]*z[-1])
        ref = x*out[0]*m*l + n*m*(d @ k)
        assert np.all((local+residual-ref) % denom == 0)
    state = np.zeros((m*l,)*(r-1)+(m,),complex)
    state[tuple(s)]=1
    state=np.fft.ifftn(state,norm='ortho').ravel()
    result=np.empty((n,)+(l,)*(r-1),complex)
    result[out]=phase((residual % denom)/denom)*state
    return result


def target(x,n,d,l):
    state=phase(x*np.arange(n)%n/n)/np.sqrt(n)
    for di in d:
        state=np.multiply.outer(state,phase(di*np.arange(l)%l/l)/np.sqrt(l))
    return state


def check(q,t,r,w,cutoff):
    m,l=2**q,2**t
    n=m**r
    plan=grid(m,l,r)
    dim=n*l**(r-1)
    rng=np.random.default_rng(dim+21)
    inputs=range(n) if dim<=1024 else np.unique(np.r_[0,n-1,n-m-1,rng.integers(0,n,12)])
    max_err=0
    max_block=0
    k=(np.arange(l)+l//2)%l-l//2
    box=np.zeros(l,complex)
    box[:w]=1/np.sqrt(w)
    phi=np.fft.ifft(box,norm='ortho')
    projection=phi.conj()*(abs(k)<cutoff)
    scalar=np.sum(abs(phi[abs(k)<cutoff])**2)**(r-1)
    for x in inputs:
        acc=np.zeros((n,)+(l,)*(r-1),complex)
        for d in product(range(l),repeat=r-1):
            col=column(x,np.array(d),m,l,r,plan,exact_check=True)
            max_err=max(max_err,np.linalg.norm(col-target(x,n,d,l)))
            if max(d,default=0)<w:
                acc+=col/np.sqrt(w**(r-1))
        for _ in range(r-1):
            acc=np.sum(acc*projection,axis=-1)
        max_block=max(max_block,np.linalg.norm(acc-scalar*target(x,n,[],l)))
    print(f'q={q} t={t} r={r} W={w} K={cutoff}: {len(inputs)*l**(r-1)} columns, '
          f'factorization {max_err:.2g}, projected {max_block:.2g}')
    assert max(max_err,max_block)<3e-13


def faults():
    plan=grid(8,4,3)
    case=(511,np.array([2,3]),8,4,3,plan)
    v=column(*case)
    for fault in ('carry','tail','offset','sign'):
        error=np.linalg.norm(v-column(*case,fault=fault))
        print(f'negative control {fault}: {error:.3g}')
        assert error>1e-2


if __name__=='__main__':
    for pars in [(2,1,3,1,1),(2,2,2,2,2),(2,2,3,2,2),(3,2,2,2,2),
                 (3,2,3,2,2),(3,3,2,4,3),(4,3,2,4,3),(2,1,4,1,1)]:
        check(*pars)
    faults()
