"""Independent finite optimization check, conditional on the coefficient-box model
F(z)=sum b_j z^j/j!, 0 <= b_j <= C, j>=1, with the alternating positive parts
at n=1,...,m. No growth or arithmetic transfer is inferred from this certificate.
"""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


class I:
    def __init__(self, a, b=None):
        if isinstance(a,I):
            self.lo,self.hi=a.lo,a.hi
        else:
            self.lo=Q(a)
            self.hi=Q(b) if b is not None else self.lo
        assert self.lo<=self.hi

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __add__(self,other):
        other=I(other)
        return I(self.lo+other.lo,self.hi+other.hi)

    __radd__=__add__

    def __sub__(self,other):
        return self+(-I(other))

    def __rsub__(self,other):
        return -self+I(other)

    def __mul__(self,other):
        other=I(other)
        vals=[x*y for x in (self.lo,self.hi) for y in (other.lo,other.hi)]
        return I(min(vals),max(vals))

    __rmul__=__mul__

    def __truediv__(self,other):
        other=I(other)
        assert other.lo*other.hi>0
        return self*I(1/other.hi,1/other.lo)

    def __rtruediv__(self,other):
        return I(other)/self


@lru_cache(None)
def E(n):
    assert 0 <= n <= 16
    # Positive series with geometric majorant after degree 180.
    x=sum(Q(n**j,factorial(j)) for j in range(181))
    return I(x,x+Q(n**181,factorial(181))/(1-Q(n,182)))


def inverse(A):
    n=len(A)
    T=[[Q(z) for z in row]+[Q(j==i) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        k=next(i for i in range(j,n) if T[i][j])
        T[k],T[j]=T[j],T[k]
        T[j]=[x/T[j][j] for x in T[j]]
        for i in range(n):
            if i!=j:
                T[i]=[x-T[i][j]*y for x,y in zip(T[i],T[j])]
    return [row[n:] for row in T]


def solve(A,b):
    return [sum(x*y for x,y in zip(row,b)) for row in inverse(A)]


def weights(k, support):
    # Find dual multipliers by solving at v_k=(-1)^k.
    nodes=range(2,k+1)
    block=[[n**j for n in range(2,k)] for j in support]
    sol=solve(block,[-((-1)**k)*k**j for j in support])+[Q((-1)**k)]
    v=dict(zip(nodes,sol))
    assert all(v[n]*(-1)**n>0 for n in nodes)
    def val(j):
        return sum(v[n]*n**j for n in nodes)
    j0=1
    while sum(abs(v[n])*n**j0 for n in range(2,k))>=k**j0:
        j0+=1
    # For all j>=j0 this sign is forced by the largest n. Exhaust the finite part.
    assert {j for j in range(1,j0+1) if val(j)==0}==set(support)
    pos=[j for j in range(1,j0) if val(j)>0]
    neg=[j for j in range(1,j0) if val(j)<0]
    return v,j0,pos,neg


def staircase():
    supports={
        2:[],3:[5],4:[3,5],5:[3,4,8],6:[3,4,7,9],7:[2,4,6,8,12],
        8:[2,4,6,7,10,13],9:[2,3,5,7,9,12,15],10:[2,3,5,7,9,11,14,17],
        11:[2,3,5,7,8,10,13,16,19],12:[1,3,4,6,8,10,12,15,17,22],
    }
    prev=I(1)
    for k,support in supports.items():
        v,j0,pos,neg=weights(k,support)
        def cap_part(n):
            if k%2:
                return I(sum(Q(n**j,factorial(j)) for j in pos))
            return E(n)-1-sum(Q(n**j,factorial(j)) for j in neg+support)
        ce=sum(v[n]*E(n) for n in v)/sum(v[n]*cap_part(n) for n in v)
        assert sum(v[n]*cap_part(n) for n in v).lo>0
        assert ce.lo>prev.hi and ce.hi-ce.lo<Q(1,10**85)
        # Solve the primal interpolation at all nodes except k. At k, equality
        # follows algebraically by summing against v, because v_k is nonzero.
        A=[[Q(n**j,factorial(j)) for j in support] for n in range(2,k)]
        b=solve(A,[E(n)-ce*cap_part(n) for n in range(2,k)])
        assert all(x.lo>0 and x.hi<ce.lo for x in b)
        def value(n):
            return ce*cap_part(n)+sum(x*Q(n**j,factorial(j)) for j,x in zip(support,b))
        assert value(1).hi<E(1).lo
        assert all((value(n)-E(n)).lo<=0<=(value(n)-E(n)).hi for n in v)
        print(f"m={k:2d} C={float(ce.lo):.15f} deltaC<1e-85 j0={j0:2d} "
              f"min_free_slack={min([float(min(x.lo,ce.lo-x.hi)) for x in b]+[float(ce.lo)]):.6g}")
        prev=ce
    # Unbounded nonnegative cone at m=13.
    support=[1,3,4,6,7,10,11,15,16,20,21]
    v,j0,pos,neg=weights(13,support)
    assert not pos and j0==41
    assert all(abs(v[n])*E(3).hi<abs(v[3])*E(n).lo for n in v if n!=3)
    dual=sum(v[n]*E(n+3) for n in v)/(13*abs(v[3]))
    active=[n for n in v if n!=3]
    b=solve([[Q(n**j,factorial(j)) for j in support] for n in active],[E(n) for n in active])
    assert all(x.lo>0 for x in b)
    def f(n):
        return sum(x*Q(n**j,factorial(j)) for j,x in zip(support,b))
    assert f(1).hi<E(1).lo and f(3).lo>E(3).hi
    primal=(f(3)-E(3))*E(3)/13
    diff=primal-dual
    assert dual.lo>0 and diff.lo<=0<=diff.hi and diff.hi-diff.lo<Q(1,10**80)
    assert Q(47791446240663,10**16)<dual.lo<dual.hi<Q(47791446240665,10**16)
    assert 5<max(x.lo for x in b)<max(x.hi for x in b)<6
    print(f"D13={float(dual.lo):.16f} j0=41, feasible primal + dual, gap interval <1e-80")
    print(f"maximal required b_j: {float(max(x.hi for x in b)):.12f}")
    for j,x in zip(support,b):
        print(f"  b[{j}]={float(x.lo):.13f}")


if __name__=='__main__':
    staircase()
