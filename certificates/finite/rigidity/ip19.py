"""IP-38. Exact sup-norm optima over all uncapped nonnegative composite
weights. The 20-point example and sparse witnesses are included below.
"""
from collections import Counter
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

REFERENCE = (
    15227, 15433, 16159, 16907, 17459, 21793, 23309, 24769, 25259, 25597,
    26063, 26077, 26123, 26147, 26167, 26179, 26329, 26363, 26413, 26483,
)
N=60666

# Sparse rational witnesses in units of 1/14 and 1/8, respectively.
CH={
    15419:4,15529:4,15539:10,15653:10,16133:4,16147:4,16309:10,16543:12,17263:10,
    17533:4,17947:4,18157:4,18343:2,20413:2,20453:4,20677:8,20687:9,20819:4,
    20837:3,21293:4,21307:2,22339:4,23309:18,24769:5,25327:4,25597:18,25979:2,
    26077:2,26167:2,28589:10,30397:4,30719:4,31537:1,31979:6,32153:1,32383:1,
    33389:4,34177:4,37609:4,38807:1,40309:6,42029:13,42143:9,42253:7,42449:4,
    42919:3,43483:4,43529:9,43739:4,44099:4,
}
OE={
    15433:6,15539:6,15653:6,16043:2,16117:2,16309:6,16409:2,17263:2,17533:2,18343:2,
    19847:2,20567:2,20737:2,20803:4,20819:2,20837:10,21307:2,21793:2,23309:10,
    24769:5,25217:2,25259:6,25597:10,26123:4,26167:4,26869:2,27313:2,28589:2,
    30719:2,31979:8,32383:1,33337:5,35209:2,35867:1,38233:2,38407:2,38533:4,
    39353:2,40183:2,40309:2,41509:2,41707:2,43529:6,44099:2,44693:2,
}


def trial(m):
    out=[]
    p=2
    while p*p<=m:
        while m%p==0:
            out.append(p)
            m//=p
        p+=1
    if m>1:
        out.append(m)
    return out


def main():
    R=REFERENCE
    assert len(set(R))==len(R)==20
    W={}
    for m in range(N//4+1,(3*N-1)//4+1):
        if len(trial(N-m))!=1:
            continue
        ps=trial(m)
        if ps[0]**5>N and len(set(ps))==len(ps):
            W[m]=((-1)**len(ps),sum(p*p<=m for p in ps),len(ps))
    A={m for m,(_,_,k) in W.items() if k>=2}
    assert len(W)==1787 and len(A)==1025 and set(R)<=set(W)
    assert Counter((s,b) for s,b,_ in W.values())=={(1,1):867,(-1,0):762,(-1,2):16,(-1,3):142}
    print("IP-19 N=60666: 1787 points, 1025 composite, 20 reference")

    def rows(m,mode):
        s,b,_=W[m]
        pair=(1,s) if mode=='CH' else (int(s<0),int(s>0))
        return [int(m%d==0)*u for d in range(1,281) for u in pair]+[b]

    for mode,sparse,den,rho in [('CH',CH,14,F(2,7)),('OE',OE,8,F(1,4))]:
        # Upper certificate. No condition on support beyond the whole cone.
        assert set(sparse)<=A and all(v>=0 for v in sparse.values())
        matrix={m:rows(m,mode) for m in W}
        target=[sum(x) for x in zip(*(matrix[m] for m in R))]
        gaps=[den*b-sum(v*matrix[m][i] for m,v in sparse.items()) for i,b in enumerate(target)]
        assert len(gaps)==561 and F(max(map(abs,gaps)),den)==rho
        # Lower certificate: dual norm-one vector. Coefficients scaled by 7 or 8.
        y=[0]*561
        y[:2]=(2, -1) if mode=='CH' else (3,1)
        y[-1]=-1
        for d in (143,187,209):
            # C,H rows use halves. Double all CH coefficients at the end.
            if mode=='OE':
                y[2*d-2]=-1
        if mode=='CH':
            y=[2*v for v in y]
            for d in (143,187,209):
                y[2*d-2:2*d]=[-1,1]
        norm=sum(map(abs,y))
        ix=[i for i,u in enumerate(y) if u]
        assert (len(sparse),len(ix))==((50,9) if mode=="CH" else (45,6))
        cost=lambda row:sum(y[j]*row[j] for j in ix)
        assert max(cost(matrix[m]) for m in A)<=0
        assert F(cost(target),norm)==rho
        print(f"  {mode}: 561 rows, min=max={rho}, primal support={len(sparse)}, "
              f"denominator={den}, dual support={len(ix)}, active residuals={sum(F(abs(g),den)==rho for g in gaps)}")
    # Global reference with 3 rows or 9 rows. Nonnegative weights are uncapped.
    # Composite weights 1 on the b=1 row and (1378/3)/16 on the b=2 row.
    for extra in ((),(143,187,209)):
        labels=(1,)+extra
        matrix={m:[int(m%d==0)*v for d in labels for v in (1,s)]+[b]
                for m,(s,b,_) in W.items()}
        w={m:(48 if b==1 else 1378 if b==2 else 0) for m,(s,b,k) in W.items()}
        assert all(w[m]==0 for m in W if m not in A)
        y=[3,-1]+[0]*(2*len(extra))+[-2]
        score=lambda m:sum(x*z for x,z in zip(matrix[m],y))
        assert max(score(m) for m in A)==0 and sum(abs(x) for x in y)==6
        gaps=[sum((48-w[m])*row[i] for m,row in matrix.items()) for i in range(len(y))]
        assert F(max(map(abs,gaps)),48)==F(sum(map(score,W)),6)==F(1382,3)
        assert sum((1+W[m][0])*score(m) for m in W)==0
        assert sum(map(score,W))==4*691
        assert all(score(m)<=4*int(m not in A) for m in W)
        print(f"  full reference {len(y)}-row optimum 1382/3, Phi3 sum=691, "
              f"primal residuals x48={gaps}; w- score=0")


if __name__=='__main__':
    main()
