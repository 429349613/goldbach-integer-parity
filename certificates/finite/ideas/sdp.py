"""Recheck g-grothendieck-sdp-divisor-box. Default replay: Python stdlib only.
Use --propose to test freshly proposed floating-point witnesses (needs NumPy).
Neither the optimization method nor any floating-point value is trusted by replay.
"""
import json
import sys
from bisect import bisect_right
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import gcd, isqrt, prod, comb
from pathlib import Path

if not __debug__:
    raise SystemExit("Do not disable assertions.")
CERT = Path(__file__).with_name("witnesses.json")
UNIT = 1 << 40
G = 10**7
P13 = (3, 5, 7, 11, 13)
SAMPLES = (
    (200002, 343, 459, 197, 287, 54, 42, 553, 422, 400),
    (500002, 551, 705, 305, 461, 75, 77, 1271, 369, 348),
    (1000002, 803, 997, 419, 665, 66, 83, 1371, 351, 343)
)

def sieve(n):
    p = bytearray([1]) * (n+1)
    p[:2] = b"\0\0"
    for k in range(2, isqrt(n)+1):
        if p[k]:
            p[k*k::k] = bytes((n-k*k)//k+1)
    return p

def liouville(n):
    assert n > 0
    sign = 1
    for d in range(2, isqrt(n)+1):
        while n % d == 0:
            sign *= -1
            n //= d
    return -sign if n > 1 else sign

def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def t(A):
    return list(zip(*A,strict=True))

def numstr(x, d=11):
    z = x * 10**d
    a = z.numerator // z.denominator
    return f"{a//10**d}.{a%10**d:0{d}d}"

def interval(lo, hi, d=11):
    assert 0 <= lo <= hi
    return f"[{numstr(lo,d)},{numstr(hi+F(1,10**d),d)}]"

def sqrtlo(x, scale=UNIT):
    assert x >= 0
    return F(isqrt((x.numerator * scale**2)//x.denominator), scale)

def sqrthi(x):
    return sqrtlo(x) + F(1,UNIT)

def box(N,M,K,p):
    W = prod(q for q in P13 if N%q)
    assert all(n%2 and n>1 and gcd(n,N)==1 for n in (*M,*K))
    assert N < 3*min(M)*min(K) <= 3*max(M)*max(K) < 2*N and N>39
    a = [liouville(m) for m in M]
    b = [liouville(k) for k in K]
    chi = [[int(gcd(N-m*k,W)==1) for k in K] for m in M]
    A = [[p[N-m*k] for k in K] for m in M]
    E, C = sum(map(sum,A)), sum(map(sum,chi))
    assert 0 < E <= C
    Y = [[C*u-E*v for u,v in zip(row,cr,strict=True)] for row,cr in zip(A,chi,strict=True)]
    assert all(u <= v for row,cr in zip(A,chi,strict=True) for u,v in zip(row,cr,strict=True))
    def bias(Z, e):
        return F(sum(s*dot(b,row) for s,row in zip(a,Z,strict=True)),e)
    beta,eta = bias(chi,C), bias(A,E)
    assert bias(Y,C*E) == eta-beta
    return C,E,Y,chi,A,beta,eta

def cut3(M):
    return max(sum(abs(dot(s,M[i:i+3])) for i in (0,3,6))
               for s in product((-1,1), repeat=3))

def transpose3(M):
    return tuple(M[(j%3)*3+j//3] for j in range(9))

def orbit(M):
    return {tuple(B[i*3+j] for i in a for j in b)
            for a in permutations(range(3)) for b in permutations(range(3))
            for B in (M,transpose3(M))}

def psd3(u,v,w,d):
    return max(abs(u),abs(v),abs(w))<=d and d**3+2*u*v*w>=d*(u*u+v*v+w*w)

def gram_lower(M):
    """Column unit Gram with rational off-diagonals, optimize all row vectors.
    Each division/isqrt rounds down. The menu suffices to separate all losers.
    """
    best = cut3(M)*G
    for B in (M,transpose3(M)):
        for x,y,z,d in ((-1,-1,-1,2),(-7,2,2,8),(-7,7,0,10),
                        (20,-77,-77,100),(68,68,-7,100)):
            assert psd3(x,y,z,d)
            for u,v,w in set(permutations((x,y,z))):
                val = 0
                for i in (0,3,6):
                    a,b,c = B[i:i+3]
                    r = d*(a*a+b*b+c*c)+2*(u*a*b+v*a*c+w*b*c)
                    val += isqrt(r*G*G//d)
                best = max(val,best)
    return best

ONE = (-2,1,1, 1,1,1, 1,1,1)
FIVE = (-2,-2,1, -2,1,-2, -2,1,1)
TRUE = (-2,1,1, 1,-2,1, 1,1,-2)

def add(x,y):
    return (x[0]+y[0], x[1]+y[1])

def mul(x,y):
    """Integers in Z[sqrt(3)]."""
    return (x[0]*y[0]+3*x[1]*y[1], x[0]*y[1]+x[1]*y[0])

def pos(x):
    a,b = x
    if min(a,b)>=0: return True
    if max(a,b)<0: return False
    return a*a>=3*b*b if a>=0 else 3*b*b>=a*a

def principal(M, ids):
    if not ids: return (1,0)
    S = (0,0)
    for perm in permutations(ids):
        inversions = sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
        p = ((-1)**inversions,0)
        for i,j in zip(ids,perm,strict=True):
            p = mul(p,M[i][j])
        S = add(S,p)
    return S

def psd3field(A):
    assert all(A[i][j] == A[j][i] for i in range(len(A)) for j in range(len(A)))
    for n in range(1,len(A)+1):
        for I in combinations(range(len(A)),n):
            assert pos(principal(A,I))

def exact_blocks():
    """Verify the two exceptional block orbits. Scaled objective is <3B-2J,...>."""
    # TRUE is -3 times a projection. Regular simplex, U=-V, attains 3*3.
    # ONE: Gram rows of the matrix have eigenvalues 6,6,0;
    # take V_2=V_3, V_1.V_2=1/4, and optimize rows, giving 3 sqrt(6).
    gram = lambda M:[[dot(M[i:i+3],M[j:j+3]) for j in (0,3,6)] for i in (0,3,6)]
    assert gram(TRUE) == [[6,-3,-3],[-3,6,-3],[-3,-3,6]]
    assert gram(ONE) == [[6,0,0],[0,3,3],[0,3,3]]
    assert psd3(1,1,4,4) and psd3(-1,-1,-1,2)
    for m,(x,y,z,d),sq in ((ONE,(1,1,4,4),6),(TRUE,(-1,-1,-1,2),9)):
        for i in (0,3,6):
            a,b,c=m[i:i+3]
            assert d*(a*a+b*b+c*c)+2*(x*a*b+y*a*c+z*b*c)==d*sq
    # FIVE: column Gram H/4; row norms (2sqrt3,2sqrt3,(3+sqrt3)/2).
    H = [[(4,0),(1,-1),(1,-1)],[(1,-1),(4,0),(-2,-1)],[(1,-1),(-2,-1),(4,0)]]
    psd3field(H)
    for i,length2 in enumerate(((0,4),(0,4),(3,1))):
        row = FIVE[3*i:3*i+3]
        q = (0,0)
        for j,k in product(range(3), repeat=2):
            q = add(q,mul((row[j]*row[k],0),H[j][k]))
        assert q == mul(length2,length2)
    # Four times the dual matrix. Sum of its diagonal /4 matches the primal.
    diag = [(0,4),(0,4),(3,1),(3,3),(0,3),(0,3)]
    D = [[(0,0)]*6 for _ in range(6)]
    s=(0,0)
    for i,h in enumerate(diag):
        D[i][i]=h
        s=add(s,h)
    for i,j in product(range(3),repeat=2):
        D[i][j+3]=D[j+3][i]=(-2*FIVE[3*i+j],0)
    assert s == (6,18)
    psd3field(D)
    lo = (3*sqrtlo(6)+F(3,2)+F(9,2)*sqrtlo(3))
    hi = (3*sqrthi(6)+F(3,2)+F(9,2)*sqrthi(3))
    return lo,hi

def small_box(p):
    N=500002
    M=[415,427,481,419,455,503]
    K=[413,545,533,577,457,571]
    C,E,Y,chi,A,beta,eta=box(N,M,K,p)
    assert [liouville(x) for x in M]==[liouville(x) for x in K]==[1,1,1,-1,-1,-1]
    assert len({x*y for x in M for y in K})==36
    assert C==18 and E==12 and beta==eta==1
    for i,j in product(range(6),repeat=2):
        assert chi[i][j]==int(i//3==j//3)
        assert A[i][j]==int(i//3==j//3 and i!=j)
        assert A[i][j]*(1+liouville(M[i]*K[j]))==2*A[i][j]
    assert cut3(TRUE)==8
    print("N=500002 D0=13 M=", M,"K=", K)
    print("chi=2 blocks J3, P=2 blocks J3-I3, E=12 C=18 beta=eta=1")
    print("P=M3/2=one M3b outcome. For all three: SDP/E=1/2; cut/E=4/9")
    lo,hi=exact_blocks()
    orbs1,orbs5=orbit(ONE),orbit(FIVE)
    blocks = {i:[] for i in range(10)}
    for B in product((1,-2),repeat=9):
        k=B.count(-2)
        tight = B in orbs1 or B in orbs5
        if B in orbs1:
            lower = 3*sqrtlo(6)
        elif B in orbs5:
            lower = F(3,2)+F(9,2)*sqrtlo(3)
        else:
            lower = F(gram_lower(B),G)
        regular = B in orbit_true
        blocks[k].append((lower,tight,cut3(B),regular))
    # Every zero on an admissible cell is free. Multiplicities are one here.
    seen=tied=matched=0
    nonopt=100
    mincut=100
    for k in range(7):
        for (u,g,c,r),(v,h,d,s) in product(blocks[k],blocks[6-k]):
            seen+=1
            tied+=int(g and h)
            matched+=int(r and s)
            mincut=min(mincut,c+d)
            if not (g and h):
                assert u+v>hi
                nonopt=min(nonopt,u+v)
    assert sum(len(B) for B in blocks.values())**2==2**18
    assert (seen,tied,matched,mincut)==(comb(18,12),648,36,14)
    print("independent binary masks=262144; without mass matching nonempty chi gives SDP=0")
    print(f"mass matched={seen}; min cut/E={F(mincut,36)}; minimizers of SDP={tied}")
    print("min SDP/E=(2sqrt(6)+1+3sqrt(3))/24",interval(lo/36,hi/36))
    print("all other SDP/E >=",numstr(nonopt/36),"; row+column matched=",matched,"all SDP/E=1/2")
    print("minimizing scaled blocks:",ONE,FIVE)

orbit_true=orbit(TRUE)


def recover(sample,p):
    """Exhaust consecutive coprime-axis intervals for the supplied dimensions.
    p is an exact primality sieve. The edge counts come from sister note line 16.
    """
    N,a,b,c,d,r,s,w,gu,gd=sample
    target={200002:984,500002:965,1000002:1004}[N]
    end=(2*N-1)//(3*(2*min(r,s)-1))
    X=[x for x in range(1,end+1) if gcd(x,N)==1]
    assert end < len(p)
    n=hit=0
    candidates=[]
    for i,x in enumerate(X[:len(X)-r+1]):
        stop=(2*N-1)//(3*X[i+r-1])
        for j in range(bisect_right(X,N//(3*x)),bisect_right(X,stop)-s+1):
            n+=1
            M=X[i:i+r]
            K=X[j:j+s]
            if sum(p[N-u*v] for u in M for v in K)!=w: continue
            hit+=1
            C,E,Y,chi,A,beta,eta=box(N,M,K,p)
            if abs((1-beta)*1000-target)<=F(1,2):
                candidates.append((M[0],M[-1],K[0],K[-1]))
    print(f"N={N}: interval boxes={n}, edge mass hits={hit}, beta-rounding hits={candidates}")
    matches=[]
    for i,j,k,l in candidates:
        if (i,j,k,l)==(a,b,c,d):
            matches.append((i,j,k,l))
            continue
        # Alternative at N=500002 is excluded by a strict spectral upper bound:
        # delta^2 (CE)^2 I - rs YY^T is positive definite, delta=0.3685.
        M=[x for x in range(i,j+1) if gcd(x,N)==1]
        K=[x for x in range(k,l+1) if gcd(x,N)==1]
        C,E,Y,*_=box(N,M,K,p)
        Q=[[(int(i0==j0)*((2*gu-1)*C*E)**2-(2000**2)*r*s*dot(Y[i0],Y[j0]))
            for j0 in range(r)] for i0 in range(r)]
        prev=1
        for z in range(r):
            pivot=Q[z][z]
            assert pivot>0
            for row in range(z+1,r):
                for col in range(row,r):
                    v,rem=divmod(pivot*Q[row][col]-Q[z][row]*Q[z][col],prev)
                    assert not rem
                    Q[row][col]=v
            prev=pivot
        print("  alternate rejected by exact Sylvester test at",F(2*gu-1,2000))
    assert len(matches)==1

def propose(Y,C):
    """Untrusted proposal. Produce integer witnesses for later independent checks."""
    import os
    for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
        os.environ[key]="1"
    import numpy as np
    rng=np.random.default_rng(20261226)
    X=np.array(Y,dtype=np.float64)/C
    r,s=X.shape
    def norm(A):
        return A / np.linalg.norm(A,axis=1,keepdims=True)
    def dual(d):
        P=np.diag(d)
        P[:r,r:]=-X/2
        P[r:,:r]=-X.T/2
        shift=max(0,-np.linalg.eigvalsh(P)[0])+1e-10
        H=np.linalg.cholesky(P+shift*np.eye(r+s))
        return [np.rint(row[:i+1]*UNIT).astype(np.int64).tolist() for i,row in enumerate(H)]
    def spectral(a,b):
        L,S,R=np.linalg.svd(X/np.sqrt(a[:,None]*b),full_matrices=False)
        d=S[0]*np.r_[a,b]/2
        w=np.r_[L[:,0]/np.sqrt(a),R[0]/np.sqrt(b)]
        return [np.rint(UNIT*w).astype(np.int64).tolist(),dual(d)]
    V=norm(rng.standard_normal((s,20)))
    for _ in range(2500):
        U=norm(X@V)
        V=norm(X.T@U)
    d=np.r_[np.linalg.norm(X@V,axis=1),np.linalg.norm(X.T@U,axis=1)]/2
    vectors=np.trunc(np.vstack((U,V))*(UNIT-4)).astype(np.int64).tolist()
    B=np.sign(V@rng.standard_normal((20,4096)))
    B[B==0]=1
    for _ in range(20):
        A=np.where(X@B>=0,1.,-1.)
        B=np.where(X.T@A>=0,1.,-1.)
    idx=np.argmax(np.sum((X@B)*A,axis=0))
    signs=np.r_[A[:,idx],B[:,idx]].astype(np.int64).tolist()
    return dict(V=vectors,H=dual(d),signs=signs,
                uniform=spectral(np.ones(r),np.ones(s)),
                diag=spectral(np.linalg.norm(X,axis=1),np.linalg.norm(X,axis=0)))

def dual_from_gram(Y,C,H):
    """Exact PSD completion, independent of the floating proposal.
    Form Z=H H^t / UNIT^2. For every i<j, set off-diagonal correction r_ij
    to reach the requested off-diagonal exactly. The diagonal increment
    |r_ij| on i and j is PSD by the 2x2 square identity.
    """
    r,s=len(Y),len(Y[0])
    n=r+s
    assert len(H)==n
    assert all(len(row)==i+1 and all(type(x) is int for x in row) for i,row in enumerate(H))
    D=[2*C*dot(row,row) for row in H]
    for i in range(n):
        for j in range(i+1,n):
            target = -Y[i][j-r]*UNIT**2 if i<r<=j else 0
            h = dot(H[i],H[j][:i+1])
            z = abs(target-2*C*h)
            D[i]+=z
            D[j]+=z
    return [F(x,2*C*UNIT**2) for x in D]

def spectral_bounds(Y,C,E,W,weighted):
    """Return certified intervals for the arithmetic and rescaled geometric bounds."""
    w,H=W
    D=dual_from_gram(Y,C,H)
    r,s=len(Y),len(Y[0])
    assert len(w)==r+s and all(type(x) is int for x in w)
    u,v=w[:r],w[r:]
    q=dot(u,[dot(row,v) for row in Y])
    assert q
    def scales(rows):
        Q=[dot(row,row) if weighted else 1 for row in rows]
        assert min(Q)>0
        return [sqrtlo(x) for x in Q],[sqrthi(x) for x in Q]
    a,A=scales(Y)
    b,B=scales(t(Y))
    # s0=norm(diag(a)^(-1/2) Y diag(b)^(-1/2)).
    lower=sqrtlo(F(q*q,1)/(dot(A,[x*x for x in u])*dot(B,[x*x for x in v])))
    upper=2*C*sqrthi(max(d/x for d,x in zip(D[:r],a,strict=True))*
                     max(d/x for d,x in zip(D[r:],b,strict=True)))
    ar=(lower*(sum(a)+sum(b))/(2*C*E),upper*(sum(A)+sum(B))/(2*C*E))
    ge=(lower*sqrtlo(sum(a)*sum(b))/(C*E),upper*sqrthi(sum(A)*sum(B))/(C*E))
    for l,h in (ar,ge):
        assert 0<l<=h and h-l<F(1,10**7)
    return ar,ge

def replay_sample(sample,p,cert):
    N,a,b,c,d,r,s,w,gu,gd=sample
    M=[x for x in range(a,b+1) if gcd(x,N)==1]
    K=[x for x in range(c,d+1) if gcd(x,N)==1]
    C,E,Y,chi,A,beta,eta=box(N,M,K,p)
    assert E==w and (len(M),len(K))==(r,s)
    print(f"{N} M=[{a},{b}] K=[{c},{d}], gcd=1, dims={r}x{s}, E={E}, C={C}")
    print("  lambda means",F(sum(map(liouville,M)),r),F(sum(map(liouville,K)),s))
    print("  eta-beta=",eta-beta,"abs",numstr(abs(eta-beta)),"M3b lower=1-beta",1-beta,numstr(1-beta))
    if N==200002:
        assert abs(eta-beta)>F(1,20)
    # Product-indexed masks, not independent entries if mk=m'k'.
    # Count every eligible binary realization with E true edges by subset-sum.
    eligible={}
    for i,m in enumerate(M):
        for j,k in enumerate(K):
            if chi[i][j] and liouville(m*k)==1:
                eligible[m*k]=eligible.get(m*k,0)+1
    counts=[1]+[0]*E
    for mult in eligible.values():
        for e in range(E,mult-1,-1):
            counts[e]+=counts[e-mult]
    assert counts[E]>0
    print(f"  all M3b masks: {len(eligible)} independent products; #mass-matched has {len(str(counts[E]))} decimal digits")
    V=cert["V"]
    assert len(V)==r+s
    assert all(len(row)==20 and all(type(x) is int for x in row) and dot(row,row)<=UNIT**2 for row in V)
    # Complete each row with a private orthogonal coordinate, leaving cross dots unchanged.
    lower=F(sum(y*dot(V[i],V[r+j]) for i,row in enumerate(Y) for j,y in enumerate(row)),UNIT**2*C*E)
    upper=sum(dual_from_gram(Y,C,cert["H"]))/E
    assert 0<lower<=upper and upper-lower<F(1,10**7)
    h=cert['signs']
    assert len(h)==r+s and all(type(x) is int and abs(x)==1 for x in h)
    signbound=F(abs(dot(h[:r],[dot(row,h[r:]) for row in Y])),C*E)
    assert signbound<=upper<1-beta
    _,unif=spectral_bounds(Y,C,E,cert['uniform'],False)
    ar,ge=spectral_bounds(Y,C,E,cert['diag'],True)
    print("  sign feasible (not optimality claim)",signbound,numstr(signbound))
    print("  SDP/E",interval(lower,upper),"GrUnif/E",interval(*unif))
    print("  GrDiag/E arithmetic",interval(*ar),"geometric",interval(*ge))
    for pair,target in ((unif,gu),(ge,gd),(ar,gd+int(N==1000002))):
        assert all(abs(x*1000-target)<F(1,2) for x in pair)
    assert upper<ge[0] and ge[1]<ar[0] and ar[1]<unif[0]

def projective(q,d):
    """Finite checks of the incidence identity used in the general family."""
    points=[(0,)*k+(1,)+tail for k in range(d)
            for tail in product(range(q),repeat=d-1-k)]
    n=(q**d-1)//(q-1)
    deg=(q**(d-1)-1)//(q-1)
    lam=(q**(d-2)-1)//(q-1)
    assert len(points)==n and deg-lam==q**(d-2)
    rows=[sum((1<<j) for j,V in enumerate(points) if dot(U,V)%q==0) for U in points]
    assert all(x.bit_count()==deg for x in rows)
    assert all((x&y).bit_count()==lam for x,y in combinations(rows,2))
    assert deg*deg==n*lam+deg-lam
    print(f"incidence q={q} d={d} n={n} degree={deg} lambda={lam} ratio^2={F(deg-lam,deg*deg)}")

def crt_example(q):
    X=5005*2**q
    N=2*X*X
    L=1<<(q//4-10)
    B=3*5005*17
    assert prod(h for h in P13 if N%h)==3 and N%3==2
    d,n=1,1
    while 1+q*n<=L//2:
        d,n=d+1,1+q*n
    assert d>=3 and n==(q**d-1)//(q-1)
    for f in (1,17):
        lo=isqrt((9*X)//(10*f))+1
        hi=isqrt((11*X)//(10*f))
        assert hi-lo+1>=n*B*L
        def first(r):
            z=1+B*(((r-1)*pow(B,-1,L))%L)
            return lo+(z-lo)%(B*L)
        for i in (0,n//2,n-1):
            a=first(2*i+1)
            b=first(1)+B*L*i
            assert lo<=a<=hi and lo<=b<=hi
            assert (a*b)%L==2*i+1 and a%B==b%B==1
            assert gcd(f*a*a*b*b,N)==1
            assert N<3*f*f*a*a*b*b<2*N
    degree=(q**(d-1)-1)//(q-1)
    print(f"CRT endpoint checks q={q} d={d} n={n} ratio^2={F(q**(d-2),degree**2)}")

def main():
    p=sieve(1000002)
    if sys.argv[1:]==['--propose']:
        cert={}
        for sample in SAMPLES:
            N,a,b,c,d=sample[:5]
            M=[x for x in range(a,b+1) if gcd(x,N)==1]
            K=[x for x in range(c,d+1) if gcd(x,N)==1]
            C,E,Y,*_=box(N,M,K,p)
            cert[str(N)]=propose(Y,C)
        # Search is optional. It must never overwrite the checked-in witnesses.
        for s in SAMPLES:
            replay_sample(s,p,cert[str(s[0])])
        print("PASS freshly proposed primal and dual witnesses")
        return
    if sys.argv[1:]:
        raise SystemExit("expected no arguments or --propose")
    cert=json.loads(CERT.read_text(encoding="ascii"))
    assert set(cert) == {str(sample[0]) for sample in SAMPLES}
    small_box(p)
    for q,d in ((2,3),(3,4),(5,4),(7,3)):
        projective(q,d)
    for q in (101,149,197):
        crt_example(q)
    for s in SAMPLES:
        recover(s,p)
        replay_sample(s,p,cert[str(s[0])])
    print("PASS: finite checks and exact interval certificates. No Goldbach claim.")

if __name__=="__main__":
    main()
