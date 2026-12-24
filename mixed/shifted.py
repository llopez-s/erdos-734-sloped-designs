"""All-mode checks of the shifted cubic comparison on binary fields.
Python 3.10+ and NumPy. Uses the independent field and Walsh routines of cubic.py.
"""
from cubic import field, fwht, require
import numpy as np


def audit(m,f,all_shifts=True):
    q,x,M,inv,sq,chi=field(m,f)
    rt=np.argsort(sq)
    cube=M[x,sq]
    epsilon=chi[1]
    code=np.zeros_like(x)
    for j in range(m):
        code+=(chi[M[:,1<<j]]<0).astype(np.int64)<<j
    require(len(set(code))==q,"dual")
    worst=0
    worst_plane=0
    uncorrected=0
    shifts=x if all_shifts else [0,1,2,q-1]
    for alpha in shifts:
        l=rt[alpha]
        D=x^alpha
        rho=rt[D]
        N=np.zeros_like(M)
        U=np.zeros_like(M)
        V=np.zeros_like(M)
        for t in x[1:]:
            N[t]=np.bincount(M[D[t]]^cube,minlength=q)-1
            U[t,1:]=chi[M[M[D[t],rho[t]],inv[1:]]]
            V[t,1:]=chi[M[M[D[t],rho[t]^l],inv[1:]]]
        K=N-epsilon*U+V
        require(np.max(abs(K))<=4)
        # Plane uses d, while columns of N,U,V,K are indexed by d/delta.
        plane=K[x[:,None],M[inv]]
        S=fwht(fwht(plane).T)
        worst_plane=max(worst_plane,int(abs(S).max()))
        # Direct orthogonality estimate on each correction separately.
        # At most three values of delta give zero factors, including delta=0.
        for term in (U,V):
            extra=term[x[:,None],M[inv]]
            norm=int(abs(fwht(fwht(extra).T)).max())
            require(max(0,norm-3*q)**2<=5*q**3,m,alpha,norm)
        if (m%2==1 and alpha<=1):
            # Two counterexamples to dropping correction terms.
            mask=(chi==1)&(x!=0)
            if alpha==0:
                require(np.all(N[x,D^1][mask]==0))
            else:
                require(np.all(U[x,D][mask]==-1) and np.all(V[x,D][mask]==1))
        for a in x:
            u=M[a,D][None,:]^x[:,None]
            fN,fU,fV=[fwht(A[x,u]) for A in (N,U,V)]
            mainN=np.zeros_like(M)
            mainU=np.zeros_like(M)
            mainV=np.zeros_like(M)
            mainN[cube[a],0]=q
            if a:
                h=code[inv[sq[a]]]
                sign=chi[M[inv[a],l]]
                mainN[cube[a],h]=epsilon*sign*q
                mainU[[0,cube[a]],h]=sign*q
                r=rt[M[x,inv[a]]]
                mainV[(x==0)|(sq[r]==M[a,r^l]),h]=q
            def check_err(F,expected,c):
                err=int(np.max(np.abs(F-expected)))
                require(max(0,err-c)**2<=4*q,m,alpha,a,err,c)
            check_err(fN,mainN,5)
            check_err(fU,mainU,2)
            check_err(fV,mainV,2)
            s=fN-epsilon*fU
            s[cube[a],0]-=q
            uncorrected=min(uncorrected,int(s.min()))
            s+=fV
            worst=min(worst,int(s.min()))
            require(max(0,-worst-9)**2<=36*q,m,a,alpha,worst)
    print(q,len(shifts),len(shifts)*q**3,uncorrected,worst,worst_plane)


if __name__=="__main__":
    print("q shifts graph-modes min-before min-after plane-max-abs")
    for m,f in [(2,0b111),(3,0b1011),(4,0b10011),(5,0b100101),
                (6,0b1000011),(7,0b10000011),(8,0b100011011),
                (9,0b1000010001)]:
        audit(m,f,m<=7)
