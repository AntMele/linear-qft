"""Small compositional tests for the proposed circuit.

A weak preparation can retain arbitrary quantum information, as can the
reader. Build the first phase circuit, including its failure flag, without
using its claimed amplitude. Use its actual output for the second check.
Use a full nondemolition reader, a modular shift and XOR for erasure.

The tensor contraction drops wires only after their final use. The success
probabilities are inputs to the reference formulas only. These tests are
finite linear-algebra checks, independent of the existence of the binary
codes at large block lengths.
"""
import numpy as np


def norm(a):
    return np.linalg.norm(a, 2)


def random_unitary(n, rng):
    return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]


def fcolumns(n):
    v=np.arange(n)
    return np.exp(2j*np.pi*np.outer(v,v)/n)/np.sqrt(n)


def complete(v, rng):
    """Supply an arbitrary unitary sending the zero basis vector to v."""
    n=len(v)
    b=random_unitary(n,rng)
    b[:,0]=v
    q,_=np.linalg.qr(b)
    q[:,0]=v
    assert norm(q.conj().T@q-np.eye(n))<1e-12
    return q


def dilation(t):
    """Unitary with prescribed Hermitian contraction as its upper-left block."""
    a,v=np.linalg.eigh(t)
    assert a.max()<=1+1e-12 and a.min()>=-1-1e-12
    a[np.abs(np.abs(a)-1)<1e-13]=1
    s=(v * np.sqrt(np.maximum(0,1-a*a)))@v.conj().T
    u=np.block([[t,-s],[s,t]])
    assert norm(u@u.conj().T-np.eye(len(u)))<1e-11
    return u


def generate(n,rng):
    f=fcolumns(n)
    prep=[]
    read=np.zeros((n,2*n,n,2*n), complex)
    prob=rng.uniform(.91,.99,size=n)
    weight=rng.uniform(.91,.99,size=n)
    projectors=[]
    disturbances=[]
    eye=np.eye(2*n,dtype=complex)
    for u in range(n):
        ket=f[:,u]
        proj=np.outer(ket,ket.conj())
        pi=np.kron(proj,np.eye(2))
        projectors.append(pi)
        noise=(eye-pi)@random_unitary(2*n,rng)[:,0]
        noise/=np.linalg.norm(noise)
        g=np.kron(ket,random_unitary(2,rng)[:,0])
        v=np.sqrt(weight[u])*g+np.sqrt(1-weight[u])*noise
        prep.append(complete(v,rng))
        t=random_unitary(2*n,rng)[:,:2]
        disturbances.append(t@t.conj().T)

        # The estimate has two workspace amplitudes for each possible label.
        err=random_unitary(2*n,rng)[:,0]
        err[2*u:2*u+2]=0
        err/=np.linalg.norm(err)
        right=np.zeros(2*n,complex)
        right[2*u:2*u+2]=random_unitary(2,rng)[:,0]
        eta=np.sqrt(prob[u])*right + np.sqrt(1-prob[u])*err
        read+=np.einsum("uv,ab->uavb",proj,complete(eta,rng))
    v=read.reshape(2*n*n,2*n*n)
    assert norm(v.conj().T@v-np.eye(len(v)))<1.e-12
    return prep,prob,weight,v,projectors,disturbances


def product_circuits(n,preps,projectors,disturbances,eps):
    f=fcolumns(n)
    first=np.zeros((n,n,4*n),complex)
    second=np.zeros((n,n),complex)
    for u in range(n):
        t=(1-eps)*projectors[u]+eps*disturbances[u]
        test=dilation(t)
        start=preps[u][:,0].reshape(n,2)
        for y in range(n):
            chi=np.roll(start,-y,axis=0).reshape(-1)
            flag=test@np.r_[chi,np.zeros(2*n)]
            first[u,y]=(flag.reshape(2,2*n)@preps[u].conj()).reshape(-1)
    for y in range(n):
        psi=first[:,y]/np.sqrt(n)
        assert abs(np.linalg.norm(psi)-1.)<1e-12
        proj=np.outer(f[:,y],f[:,y].conj())
        check=(1-eps)*proj+eps*(np.eye(n)-proj)
        for a in range(n):
            kicked=np.roll(psi,-a,axis=0)
            # All first-circuit workspace must be zero at this point.
            second[a,y]=np.vdot(psi[:,0],check@kicked[:,0])
    return first[:,:,0],second


def compose(n,first,second,read):
    out=np.zeros((n,n),complex)
    v=read.reshape(n,2*n,n,2*n)
    for x in range(n):
        for a in range(n):
            u=(x+a)%n
            data=first[u]/np.sqrt(n)
            # Row indices after the reader are (Fourier wire,
            # estimate, two-dimensional garbage).
            estimates=(v[:,:,:,0]@data).reshape((n,n,2))
            # XOR the estimate into the old input. Only the displayed
            # slice has a zero there. This commutes with the inverse reader.
            keep=np.arange(n)^u==0
            estimates[:,~keep,:]=0
            erased=read.conj().T@estimates.reshape(-1)
            restored=erased.reshape((n,2*n))[:,0]*second[a].conj()
            out[:,x]+=restored/n
    return out


def trials():
    rng=np.random.default_rng(349)
    for eps in (0,1e-6,1e-3):
        worst=np.zeros(3)
        count=0
        for n in (2,4,8):
            f=fcolumns(n)
            for _ in range(8):
                A,p,r,reader,test,mix=generate(n,rng)
                b,d=product_circuits(n,A,test,mix,eps)
                got=compose(n,b,d,reader)
                z=r.mean()**2*np.mean(r*p)
                assert .5<z<=1
                local=norm(got-z*f)
                assert local<=4*eps+1e-12
                before=got/(2*z)
                amp=3*before-4*before@before.conj().T@before
                err=norm(amp-f)
                assert err<60*eps+1e-12
                # Squared norm of the difference of the full isometries.
                joint2=norm(2*np.eye(n)-f.conj().T@amp-amp.conj().T@f)
                assert joint2<=2*err+1e-12
                worst=np.maximum(worst,[local,err,joint2])
                count+=1
        print(f"Combined preparation, two checks and erasure: {count} circuits at eta={eps:g}, "
              f"max block error {worst[0]:.3g}, after amplification {worst[1]:.3g}, "
              f"max squared joint error {worst[2]:.3g}")


if __name__=="__main__":
    trials()
