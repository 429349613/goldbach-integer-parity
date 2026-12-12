"""Outward integer bounds for the original central fifth-rough ratio."""
from fractions import Fraction as Q
from math import ceil
from functools import cache
from itertools import product
import numpy as np

from even_endpoint_packing import triple_volume_upper
from marked_sieve_bounds import log_bounds

# Exponent units. Endpoints 1/13, .144, 1/5 and the source grid are exact.
E = 2_600_000
GRID = 2000
STEP = E//GRID
FINE = 32768
SCALE = 10**8
KAPPA = E*7//32
# Upper bound for alpha*(7/32) with alpha=1.001. The activity wall uses it too.
AK = (1001*KAPPA+999)//1000
H = E//13
Z = E//5
OLD_D = Q(148035,100000)


def sieve_tables():
    """Integer mesh for e^(-gamma) f,F; bounds follow from the two delays."""
    m = FINE
    length = 9*m+1
    fl,fu,Fl,Fu = (np.zeros(length,dtype=np.int64) for _ in range(4))
    j = np.arange(m,3*m+1)
    Fl[j] = 2*SCALE*m//j
    Fu[j] = (2*SCALE*m+j-1)//j
    for k in range(2,9):
        j = np.arange(k*m+1,(k+1)*m+1)
        start = k*m
        fl[j] = (start*fl[start]+np.cumsum(Fl[j-m]))//j
        fu[j] = (start*fu[start]+np.cumsum(Fu[j-m-1])+j-1)//j
        if k>=3:
            Fl[j] = (start*Fl[start]+np.cumsum(fl[j-m-1]))//j
            Fu[j] = (start*Fu[start]+np.cumsum(fu[j-m])+j-1)//j
    return fl,fu,Fl,Fu


def vcap(lo,hi):
    """A full marked exponent b in [lo,hi] occupies the middle slot."""
    return np.minimum(np.minimum((E+lo)//2,(32*E-34*hi)//39),
                      (2*E-AK-3*hi)//2)


def wcap(t1,t2,t3):
    return np.minimum(np.minimum((132*E-68*t3)//214,(5*E-AK-3*t3)//8),
                      E-2*t2)


def rank_caps(l,u,v,w):
    """First two explicit exponents in [l,u],[v,w]; third at most w."""
    base = vcap(l,u)
    eligible = (4*u<E-AK) & (107*u<25*E)
    w1 = wcap(u,w,w)
    alt = np.maximum.reduce(np.broadcast_arrays(vcap(v,w),vcap(l+v,u+w),
                                                np.where(2*w1>E+u,w1,0)))
    return np.maximum(base,np.where(eligible,alt,0))


def one_cap(lo,hi):
    # Split by the *actual* second prime. On either side of the crossing
    # the same total level works; if it is absent the low-rank argument applies.
    base=vcap(lo,hi)
    w=wcap(hi,hi,hi)
    alt=np.where(2*w>E+hi,w,0)
    split=(E-AK+3*lo)//7
    short=wcap(hi,hi,np.maximum(0,split-lo))
    # Large-pair branch uses t1+t2 in [split,2hi].
    both=np.minimum(vcap(split,2*hi),short)
    alt=np.maximum(alt,np.where((split>=hi)&(2*short>E+hi),both,0))
    return np.maximum(base,np.where((107*hi<25*E)&(4*hi<E-AK),alt,0))


def labelled_caps(n0,n1,marks):
    """For each short-column interval take every placement of the explicit marks.

    Exactly one slot is reserved for marks only. The other two receive the
    two factors of a well-factorable residual. All exponents are integer units.
    """
    best=0
    for placement in product(range(3),repeat=len(marks)):
        lower=[0,0,0]
        upper=[0,0,0]
        for slot,(lo,hi) in zip(placement,marks,strict=True):
            lower[slot]=lower[slot]+lo
            upper[slot]=upper[slot]+hi
        a,b,c=upper
        # Fixed first slot. The middle capacity must be >= b and >= 2T-1+2w.
        w=n1-lower[0]
        top=np.minimum((5*E-AK-7*w)//8,(132*E-182*w)//214)
        top=np.minimum(top,(2*E-AK-w-3*b)//2)
        top=np.minimum(top,(64*E-46*w-68*b)//78)
        top=np.minimum(top,E-2*w-a-c)
        fits=(a<n0) | (a==0)
        best=np.maximum(best,np.where(fits&(top>a+b+c),top,0))
        # Fixed middle or third slot. Put the first capacity just below n.
        top=vcap(lower[1],b)
        best=np.maximum(best,np.where(fits&(top>n1+b+c),top,0))
        nc=n0+lower[2]
        top=np.minimum(E-n1-c,(2*E-AK+3*nc)//5)
        top=np.minimum(top,(64*E+68*nc)//146)
        best=np.maximum(best,np.where(fits&(top>n1+c+b),top,0))
    return best


def mark_grid():
    # Entire existing mark range; the old denominator changes branch at .144.
    br=[H,144*E//1000, Z]
    return np.concatenate([np.linspace(a,b,2049,dtype=np.int64)[:-1]
                           for a,b in zip(br,br[1:])]+[np.array([Z])])


def second_source_table(tables, grid, group):
    """Savings upon reopening a positive first lower bound, capped only after coarsening."""
    _,_,Fl,Fu=tables
    g=grid[::group]
    ul,uh=g[:-1],g[1:]
    unit=E//1000
    upper_caps=np.arange(500,602,dtype=np.int64)*unit
    ns=np.arange(Z,E//2,E//100)[:,None]
    lut=np.zeros((len(ns)+1,len(ul),len(upper_caps)),dtype=np.int64)
    for i,(t0,t1) in enumerate(zip(ul,uh,strict=True)):
        cap=rank_caps(t0,t1,ul,uh)
        # For triple sources the smallest source prime is >=1/5. It can
        # share slot one with t even when the middle slot holds u alone.
        single=vcap(ul,uh)
        pair=vcap(t0+ul,t1+uh)
        cap=np.maximum.reduce([cap,np.where(single-uh>E//3,single,0),
                              np.where(pair-t1-uh>E//3,pair,0)])
        by_source=labelled_caps(ns,ns+E//100,[(t0,t1),(ul,uh)])
        cap=np.vstack((cap,np.maximum(by_source,cap)))
        support=(uh<=t0)&(t1+2*uh<cap)&(2*t1<cap)
        idx_new=np.maximum(0,(cap-t1-uh)*FINE//uh)
        weight=(SCALE*E*(uh-ul)//(ul*uh))*(int(t1)-int(t0))//int(t1)
        for j,upper in enumerate(upper_caps):
            old_s=((upper-t0-ul)*FINE+ul-1)//ul
            good=support&(old_s>=FINE)&(idx_new>=FINE)
            delta=np.maximum(0,Fl[np.maximum(FINE,old_s)]-Fu[np.maximum(FINE,idx_new)])
            lut[:,i,j]=((delta*good)@weight)//SCALE
    return lut


def source_certificate(tables, grid):
    fl,_,_,Fu=tables
    lo,hi=grid[:-1],grid[1:]
    weights=SCALE*E*(hi-lo)//(lo*hi)  # integral dt/t^2, rounded down
    common=one_cap(lo,hi)-hi
    root=int(wcap(H,H,H))
    assert 2*root>E+H and H*107<25*E and 4*H<E-AK
    ref=E//2
    initial=26*int(Fu[root*FINE//H])
    common_f=fl[np.maximum(0,common)*FINE//hi]
    base=initial-2*int(common_f@weights)//SCALE
    group=8
    second=second_source_table(tables,grid,group)
    indexes=np.arange(second.shape[1])

    def addback(rem,columns):
        eligible=(rem>2*hi).reshape(-1,group).all(axis=1)
        total=(rem+hi).reshape(-1,group).max(axis=1)
        ceiling=(total+E//1000-1)//(E//1000)-500
        assert min(ceiling)>=0 and max(ceiling)<second.shape[2]
        best=second[0,indexes,ceiling]
        for low,high in columns:
            n=(low-Z)//(E//100)
            if 0<=n<second.shape[0]-1 and high<=Z+(n+1)*(E//100):
                best=np.maximum(best,second[n+1,indexes,ceiling])
        return 2*int(np.sum(best*eligible))

    base-=addback(common,[])

    @cache
    def option(low,high):
        # Restrict to a truly short column on this box.
        if high>=E//2:
            return ref,np.zeros(len(lo),dtype=np.int64)
        d=min(E-high,(2*E-AK+3*low)//5)
        if d<high:
            d=ref
        marked=labelled_caps(low,high,[(lo,hi)])
        return d,np.maximum(d,marked)-hi

    gains=[Q(0),Q(0)]
    rows=0
    # Retain the uniform upper cap in partially covered boundary cells.
    for i in range(GRID//5,GRID//3):
        a,A=i*STEP,(i+1)*STEP
        for j in range(i+1,(GRID-i)//2):
            b,B=j*STEP,(j+1)*STEP
            c,C=E-A-B,E-a-b
            if c<B: continue
            columns=[(a,A),(b,B),(c,C),(a+b,A+B)]
            opts=[option(l,h) for l,h in columns]
            d=max([root]+[o[0] for o in opts])
            rem=np.maximum.reduce([common]+[o[1] for o in opts])
            val=26*int(Fu[d*FINE//H])-2*int(fl[rem*FINE//hi]@weights)//SCALE-addback(rem,columns)
            saving=max(0,base-val)
            if saving:
                gains[int(a>=E//4)]+=Q((saving*STEP**2*E*10**10)//(SCALE*A*B*C),10**10)
                rows+=1
    mass=triple_volume_upper()
    return (Q(base,SCALE)*mass-sum(gains))/3, (base,rows,gains)


def denominator_certificate(tables, grid):
    fl,fu,Fl,Fu=tables
    lo,hi=grid[:-1],grid[1:]
    base=5708*E//10000
    # Previously certified per-mark total. Use an upper bound when subtracting.
    old_hi=np.where(lo>=144*E//1000,np.minimum((E+hi+1)//2,(2*E-KAPPA-3*lo+1)//2),base)
    cuts=np.arange(0,E//3+1,STEP*8)
    cuts=np.append(cuts,(E+2)//3)
    n0,n1=cuts[:-1,None],cuts[1:,None]
    first=np.maximum(one_cap(lo,hi),np.min(labelled_caps(n0,n1,[(lo,hi)]),axis=0))
    # Baseline retained below .144 by the lower-root support parity.
    lower=np.maximum(np.where(lo>=144*E//1000,vcap(lo,hi),base),first)
    # For decreasing F the old lower endpoint takes ceil(s), new upper floor(s).
    idx_old=((old_hi-lo)*FINE+lo-1)//lo
    idx_new=(lower-hi)*FINE//hi
    weights=SCALE*E*(hi-lo)//(lo*hi)
    first_gain=int(np.maximum(0,Fl[idx_old]-Fu[idx_new])@weights)
    # Bounds on a whole (t,u) rectangle, only wholly ordered cells enter.
    # Integrate over u>=1/13 (the existing frozen lower endpoint).
    pair_gain=0
    # Both ends are from the same fixed grid. Coarsen only the quadrature.
    g=grid[::8]
    for t0,t1 in zip(g[:-1],g[1:]):
        ul,uh=g[:-1],g[1:]
        fine=(lo>=t0)&(hi<=t1)
        prev=int(np.max(np.maximum(old_hi[fine],first[fine])))
        cap=rank_caps(t0,t1,ul,uh)
        by_column=labelled_caps(n0,n1,[(t0,t1),(ul,uh)])
        cap=np.maximum(cap,np.min(by_column,axis=0))
        s0=np.maximum(0,(prev-t0-ul)*FINE+ul-1)//ul
        s1=np.maximum(0,(cap-t1-uh)*FINE)//uh
        delta=np.maximum(0,fl[s1]-fu[s0])
        # The expansion of the first upper requires legal upper parameter >1.
        use=(uh<=t0)&(2*t1<base)&(t1+2*uh<cap)&(2*t1<cap)
        # dt/t >= dt/t1; du/u^2 is exact before rounding.
        weight=(SCALE*E*(uh-ul)//(ul*uh))*(int(t1)-int(t0))//int(t1)
        pair_gain+=int((delta*use)@weight)
    return OLD_D+Q(2*(first_gain+pair_gain),3*SCALE**2),(first_gain,pair_gain)


if __name__ == "__main__":
    tab=sieve_tables()
    grid=mark_grid()
    numerator,one=source_certificate(tab,grid)
    denominator,two=denominator_certificate(tab,grid)
    print("source uniform K, positive cells, integrated saving",one)
    print("denominator gains in units 2/(3*10^16)",two)
    print("upper numerator / U",float(numerator),"lower denominator / U",float(denominator))
    print("upper T3/M rounded up at 1e-8",ceil(10**8*numerator/denominator))
    assert numerator<Q("0.918284847") and denominator>Q("1.481663266")
    assert numerator/denominator<Q("0.61976623")
    # h3 with all three exponents above 1/4. Positive Taylor series after
    # y=(t-2)/t in integral_2^3 log(t-1)/t dt.
    coeff=Q(0)
    high=Q(0)
    for j in range(1,25):
        if j%2:
            coeff+=Q(2,j)
        high+=coeff/((j+1)*3**(j+1))
    uniform,_,(low_gain,high_gain)=one
    low_ratio=(Q(uniform,SCALE)*(triple_volume_upper()-high)-low_gain)/(3*denominator)
    high_ratio=(Q(uniform,SCALE)*(high+Q(1,3**25))-high_gain)/(3*denominator)
    assert low_ratio<Q("0.395180") and high_ratio<Q("0.224587")
    print("two minimum-factor regions, rounded up at 1e-6",
          ceil(10**6*low_ratio),ceil(10**6*high_ratio))
    volume_lo=triple_volume_upper()-Q(4,2**32)
    theta=Q(153,256)
    _,log_hi=log_bounds(5*theta-1)
    assert volume_lo/log_hi>Q("0.5908759")
