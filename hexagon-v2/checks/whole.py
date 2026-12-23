"""Composition of the two product circuits with the label reader.

The exact zero blocks are diluted to unitary matrices with a failure bit.
The first operation has label-dependent amplitude r, the inverse operation
constant amplitude mean(r)^2. The erasure estimate also has label-dependent
probability p. Both successful and unsuccessful components are kept until
the joint zero block is taken. In a negative control the second operation
can turn a failure of the first one back into success.
"""
import numpy as np


def e(t):
    return np.exp(2j*np.pi*t)


def rotate(state, amplitude, axis):
    # Apply [[a, -sqrt(1-|a|^2)], [sqrt(1-|a|^2), conj(a)]] to a flag.
    b = np.sqrt(np.maximum(0, 1-abs(amplitude)**2))
    clean, garbage = np.moveaxis(state,axis,0)
    return np.moveaxis(np.stack([amplitude*clean-b*garbage,
                                 b*clean+np.conj(amplitude)*garbage]),0,axis)


def run(n, r, p, a, bad=False):
    # Two flag qubits, a reader ancilla, output y, and input x.
    J=np.arange(n)
    u=(J+a)%n
    basis=e(np.outer(J,J)/n)/np.sqrt(n)
    state=np.zeros((2,2,2,n,n),complex)
    state[0,0,0,:,:]=1/np.sqrt(n)
    state=rotate(state,r[u]*e(J[:,None]*u/n),0)
    # The reader is represented after contracting the old input to zero.
    # In the Fourier basis its amplitude is either p[u] (matching estimate)
    # or some other conditional success probability if the label is wrong.
    kernel=np.full((n,n),1.)
    for i,t in enumerate(u):
        kernel[:,i]=(1-p)/(n-1)
        kernel[t,i]=p[t]
    fy=np.einsum("zy,abcyj->abczj",basis.conj().T,state)
    state=rotate(fy,kernel,2)
    state=np.einsum("yz,abczj->abcyj",basis,state)
    state=rotate(state,r.mean()**2*e(-a*J[:,None]/n),0 if bad else 1)
    return state[0,0,0]


def trials():
    rng=np.random.default_rng(998)
    worst=0.
    fault=0.
    gap=0.
    for n in (2,4,8,16):
        basis=e(np.outer(np.arange(n),np.arange(n))/n)/np.sqrt(n)
        for _ in range(10):
            r=rng.uniform(.85,.99,n)
            p=(r+rng.uniform(.9,1,n))/2
            want=r.mean()**2*np.mean(r*p)
            test=sum(run(n,r,p,a) for a in range(n))/n
            shortcut=sum(run(n,r,p,a,True) for a in range(n))/n
            worst=max(worst,np.linalg.norm(test-want*basis,2))
            fault=max(fault,np.linalg.norm(shortcut-want*basis,2))
            gap=max(gap,abs(want-r.mean()**3*p.mean()))
            assert want>.5
            z=test/(2*want)
            assert np.linalg.norm(3*z-4*z@z.conj().T@z-basis,2)<1e-12
    assert worst<1e-12 and fault>1e-3 and gap>1e-5
    print(f"One amplification, 40 circuits, worst norm error {worst:.3g}")
    print(f"Reused flag: error {fault:.3g}. Product of separate means: {gap:.3g}.")


if __name__=="__main__":
    trials()
