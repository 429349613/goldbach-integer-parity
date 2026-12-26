"""Independent replay of the SV-85 section 4.2 continuous layer certificate.

Inputs are two hash-pinned JSON files. This script does not execute or import
other local code. SHA-256 is computed after CRLF to LF normalization.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement as multisets, permutations
from math import comb, factorial as fac, gcd, lcm, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
INPUTS = {
    'integral_roots.json': '637b58f2baed601fab56bdb614d9a245ec99455887ee951b313703a454a4b2e6',
    'integral_certificate.json': 'c0c72b253b9c5ac5888f8e28c05c2ec8edd6f08da94feece6a78a13dba5f9308',
}
UNIT = 10**18
REPORT = 10**15
TIGHT = 10**23

def read_data(file):
    data = (HERE/file).read_text(encoding="utf8").encode("utf8")
    assert sha256(data).hexdigest() == INPUTS[file], file+' changed'
    print(file, 'sha256', INPUTS[file])
    return json.loads(data)

def down(x):
    return F((x*UNIT).__floor__(), UNIT)

def dec(x, digits=18):
    t=(x * 10**digits).__floor__()
    return f'{t//10**digits}.{t%10**digits:0{digits}d}'

def mul(a,b):
    v=[F(0)]*(len(a)+len(b)-1)
    for i,s in enumerate(a):
        for j,t in enumerate(b):
            v[i+j]+=s*t
    return v

def isometry_check():
    # Expansion in X=1/s for the exponential test in the measure normalization.
    # The nonempty convolution layers are exp(B)-1, where B starts at degree 2.
    degree=26
    for u,v in [(1,1),(1,7),(2,3),(3,11),(8,5)]:
        series=[F(0)]+[F((-1)**(j+1)*(u**j+v**j-(u+v)**j),j) for j in range(1,degree+1)]
        assert series[1]==0
        layers=[F(0)]*(degree+1)
        term=[F(1)]+[F(0)]*degree
        for k in range(1,degree//2+1):
            term=[x/k for x in mul(term,series)[:degree+1]]
            layers=[a+b for a,b in zip(layers,term)]
        assert layers==[0,0]+[u*v*(-u-v)**(j-2) for j in range(2,degree+1)]
    print('exponential kernel: 5 rational series tests through order 26 PASS')

def first_layers(tight):
    # t=4-u in [0,1]. For the independent bound use
    # u*w(u)=1+log(3-t)+int_t^1 log(2-y)/(3-y) dy,
    # expanding both varying logs by *positive* differences.
    if tight:
        n=64
        L2=sum(F(1,j*2**j) for j in range(1,n+1))
        log3=[F(1,j*3**j) for j in range(1,n+1)]
        base=[1+L2+sum(log3)]+[-v for v in log3]+[F()]*(n+1)
        integrand=[L2]+[-F(1,j*2**j) for j in range(1,n+1)]
    else:
        # Reconstruct the original directed truncation at precision 32.
        n=32
        L2=sum(F(2,j*3**j) for j in range(1,2*n,2))
        base=[1+L2]+[F()]*(2*n+1)
        integrand=[1+L2-F(1,(n+1)*2**n)]+[-F(1,j*2**j) for j in range(1,n+1)]
    assert sum(integrand)>=0
    for j,c in enumerate(mul(integrand,[F(1,3**i) for i in range(1,n+2)]),1):
        base[0]+=c/j
        base[j]-=c/j
    omega=mul(base,[F(1,4**i) for i in range(1,n+2)])
    poly=[F(197,100),-F(77,100),-F(1,5)] # (P(0)-P(t))/t
    d0=(4*omega[0]-1)/25
    d1=F(4,25)*sum(c/(j+2) for j,c in enumerate(mul(omega,mul(poly,poly))))
    return down(d0), down(d1)

@cache
def signed_perms(n):
    out=[]
    for p in permutations(range(n)):
        parity=sum(p[i]>p[j] for i,j in combinations(range(n),2))
        out.append(((-1)**parity,p))
    return tuple(out)

def det(vertices):
    # Leibniz determinant expanded on affine differences, not Bareiss.
    rows=[tuple(a-b for a,b in zip(v,vertices[0])) for v in vertices[1:]]
    return sum(sign*prod(row[i] for row,i in zip(rows,p)) for sign,p in signed_perms(len(rows)))

def volume_moment(r,power):
    # Irwin-Hall density restricted to the ordered region, 1 <= sum <= 3.
    return sum(F((-1)**j*comb(r,j)*comb(power,i)*j**(power-i)*
                (max(3-j,0)**(r+i)-max(1-j,0)**(r+i)),(r+i)*fac(r-1)*fac(r))
               for j in range(4) for i in range(power+1))

def geometry(r,simplices):
    faces=defaultdict(list)
    totals=[F(),F(),F()]
    roots=[]
    for simplex in simplices:
        assert len(simplex)==r+1
        assert all(len(v)==r+1 and all(type(x) is int for x in v) and v[-1]>0 and gcd(*v)==1
                   and 0<=v[0] and v==sorted(v) for v in simplex)
        g=lcm(*(v[-1] for v in simplex))
        vs=[tuple(c*(g//v[-1]) for c in v[:-1]) for v in simplex]
        signed=det(vs)
        assert signed
        volume=F(abs(signed),g**r*fac(r))
        s=[sum(v) for v in vs]
        assert g<=min(s)<max(s)<=3*g and not min(s)<2*g<max(s)
        for k in range(1,r+1):
            for J in combinations(range(r),k):
                values=[sum(v[i] for i in J) for v in vs]
                assert not min(values)<g<max(values)
        totals[0]+=volume
        totals[1]+=volume*sum(s)/(g*(r+1))
        totals[2]+=volume*(sum(s)**2+sum(t*t for t in s))/(g*g*(r+1)*(r+2))
        for i in range(r+1):
            face=sorted(k for k in range(r+1) if k!=i)
            face.sort(key=lambda j:simplex[j])
            key=tuple(tuple(simplex[k]) for k in face)
            side=det([vs[k] for k in face]+[vs[i]])
            assert abs(side)==abs(signed)
            faces[key].append(side)
        roots.append((vs,g,volume))
    for face,sides in faces.items():
        if len(sides)==2:
            assert sides[0]*sides[1]<0
        else:
            assert len(sides)==1
            assert (all(v[0]==0 for v in face)
                    or any(all(v[i]==v[i+1] for v in face) for i in range(r))
                    or any(all(sum(v[:-1])==t*v[-1] for v in face) for t in (1,3)))
    assert totals==[volume_moment(r,k) for k in range(3)]
    print(f'r={r} root_count={len(roots)} facets={len(faces)} ordered moments I0/I1/I2',
          *map(str,totals),flush=True)
    return roots

@cache
def moments_plan(n):
    # Sum over cycles of permutations. Group by the cycle of the lowest bit.
    out=[]
    for mask in range(1,1<<n):
        bit=mask & -mask
        sub=mask^bit
        pieces=[]
        while True:
            pieces.append((sub|bit,mask^bit^sub))
            if not sub: break
            sub=(sub-1)&(mask^bit)
        out.append((mask^bit,bit.bit_length()-1,fac(mask.bit_count()-1),pieces))
    return out

def linear_moment(rows):
    # Coefficients before the last linear factor h in the expectation
    # prod_{a in rows}(a.lambda) * (h.lambda) for uniform barycentric lambda.
    # Missing normalization is r!/(r+len(rows)+1)!.
    m=len(rows[0])
    products=[(1,)*m]
    traces=[0]
    moments=[1]
    for prev,i,fact,pieces in moments_plan(len(rows)):
        row=tuple(x*y for x,y in zip(products[prev],rows[i]))
        products.append(row)
        traces.append(fact*sum(row))
        moments.append(sum(traces[c]*moments[k] for c,k in pieces))
    result=[0]*m
    for mask,row in enumerate(products):
        weight=fac(mask.bit_count())*moments[-1-mask]
        if weight:
            for i,t in enumerate(row):
                result[i]+=weight*t
    return result

def selftest_moment():
    # Distinct algorithm: multiply ordinary monomials with no Bernstein conversion.
    for r in (2,3,4,5):
        m=r+1
        rows=[tuple((3*i+5*j+2*i*j+17)%11 for j in range(m)) for i in range(r+3)]
        poly={(0,)*m:1}
        for row in rows:
            q=defaultdict(int)
            for e,w in poly.items():
                for i,v in enumerate(row):
                    q[e[:i]+(e[i]+1,)+e[i+1:]]+=w*v
            poly=q
        right=sum(w*prod(map(fac,e)) for e,w in poly.items())
        left=sum(a*b for a,b in zip(linear_moment(rows[:-1]),rows[-1]))
        assert left==right
    print('independent Dirichlet moment tests r=2,3,4,5 PASS')

def values(v,g):
    # 500*g^3 times the two homogeneous functions. Signed subset sums are
    # recomputed on the current simplex, with no use of subdivision data.
    items=[(g,1)]
    for d in v:
        items += [(h-d,-s) for h,s in items if h>d]
    A=B=0
    for h,s in items:
        z=h*s
        A+=z
        B+=z*((137*g-20*h)*h-17*g*g)
    return 500*g*g*A,B

@cache
def triples(m):
    return list(multisets(range(m),3))

def numerator(vs,g,sa,sb,phi):
    # Recover the cubic Bernstein coefficients by third polarization:
    # 6T(i,j,k) = H(i+j+k) - H(i+j) - H(j+k) - H(k+i) + H(i)+H(j)+H(k).
    m=len(vs)
    one=[values(v,g) for v in vs]
    two={(i,j): values(tuple(x+y for x,y in zip(vs[i],vs[j])),2*g)
         for i,j in multisets(range(m),2)}
    s=sum(phi)
    total=0
    for i,j,k in triples(m):
        da,db=values(tuple(x+y+z for x,y,z in zip(vs[i],vs[j],vs[k])),3*g)
        a=da+one[i][0]+one[j][0]+one[k][0]-two[i,j][0]-two[i,k][0]-two[j,k][0]
        b=db+one[i][1]+one[j][1]+one[k][1]-two[i,j][1]-two[i,k][1]-two[j,k][1]
        total+=min(sa*a,sb*b)*(s+phi[i]+phi[j]+phi[k])
    return max(0,total)

def ceildiv(a,b): return -(-a//b)

@cache
def vertex_reciprocal(u,g):
    # Independent method: -log(1-y) at y=(u-2g)/(u-g) in [0,1/2].
    if u<=2*g: return ceildiv(TIGHT*u,g)
    val=TIGHT
    low=0
    for j in range(1,81):
        val=val*(u-2*g)//(u-g)
        low+=val//j
    return ceildiv(u*TIGHT*TIGHT,g*(TIGHT+low))

@cache
def old_reciprocal(u,g):
    if u<=2*g: return ceildiv(REPORT*u,g)
    t=F(u-2*g,u)
    log=sum((2*REPORT*t**i/i).__floor__() for i in range(1,32,2))
    return ceildiv(u*REPORT*REPORT,g*(REPORT+log))

def contribution(vs,g,vol,leaf):
    r=len(vs)-1
    assert type(leaf) is list and len(leaf)==r+3 and all(type(x) is int for x in leaf)
    sa,sb,*phi=leaf
    assert abs(sa)==abs(sb)==1 and min(phi)>=0 and max(phi)<=10**6
    if not any(phi): return 0,0
    num=numerator(vs,g,sa,sb,phi)
    if not num: return 0,0
    coeff=linear_moment([*zip(*vs),phi,phi])
    assert min(coeff)>=0 and sum(coeff)>0
    uu=[4*g-sum(v) for v in vs]
    a,b=min(uu),max(uu)
    assert g<=a<b<=3*g and not a<2*g<b
    lo,hi=old_reciprocal(a,g),old_reciprocal(b,g)
    sec=[ceildiv((b-u)*lo+(u-a)*hi,b-a) for u in uu]
    tight=[vertex_reciprocal(u,g) for u in uu]
    top=4*vol.numerator*fac(r)*fac(2*r+3)*num*num*UNIT
    base=vol.denominator*fac(r+4)**2*500**2*g**(6-r)
    def part(v,p):
        assert min(v)>0
        return top*p//(base*sum(c*w for c,w in zip(coeff,v)))
    return part(sec,REPORT),part(tight,TIGHT)

def layer(r,roots,stream):
    pos=0
    depth=leaves=positive=0
    series=[0,0]
    def visit(vs,g,vol,h):
        nonlocal pos,leaves,positive,depth
        token=stream[pos]
        pos+=1
        if type(token) is int:
            i,j=divmod(token,r+1)
            assert 0<=i<j<=r and h<24
            midpoint=tuple(a+b for a,b in zip(vs[i],vs[j]))
            for replace in [j,i]:
                child=[tuple(2*n for n in v) for v in vs]
                child[replace]=midpoint
                visit(child,2*g,vol/2,h+1)
            return
        leaves+=1
        depth=max(depth,h)
        n1,n2=contribution(vs,g,vol,token)
        positive+=int(n1>0)
        series[0]+=n1
        series[1]+=n2
    for v,g,vol in roots:
        visit(v,g,vol,0)
    assert pos==len(stream)==2*leaves-len(roots)
    print(f'r={r} tokens={pos} leaves={leaves} positive={positive} depth={depth} directed units',*series,flush=True)
    return [F(n,UNIT) for n in series]

def main():
    if not __debug__: raise SystemExit('Do not disable assertions')
    # P'(x) near x=0, then its ordinary square integral, no quadrature.
    derivative=[-F(197,100),F(154,100),F(60,100)]
    ew2=4*sum(c/(i+1) for i,c in enumerate(mul(derivative,derivative)))
    assert ew2==F(41509,7500)
    top=4-ew2/25
    goal=3-top/F(13343,10000)
    print('EW2',ew2,'numerator',top,'goal',goal,dec(goal))
    isometry_check()
    selftest_moment()
    roots=read_data('integral_roots.json')
    cert=read_data('integral_certificate.json')
    assert cert['format']=='sv85-ordered-bernstein-v1'
    assert sorted(roots)==sorted(cert['layers'])==['2','3','4','5']
    bounds=[list(first_layers(False)),list(first_layers(True))]
    for j,pieces in enumerate(bounds):
        print(j,'D0,D1',*[dec(v) for v in pieces],flush=True)
    for r in range(2,6):
        values=layer(r,geometry(r,roots[str(r)]),cert['layers'][str(r)])
        for i,x in enumerate(values): bounds[i].append(x)
    # Compare exact integers only after recomputing all the moments and partitions.
    claimed=[49833318624983485,85220177621377824,24467458551723548,
             6377158650173935,1611734608311964,627257298482925]
    assert [v*UNIT for v in bounds[0]]==claimed
    improved=[49833318625094037,85220177621429375,24467577100730947,
              6378257184177627,1612747706197654,628660406489931]
    assert [v*UNIT for v in bounds[1]]==improved
    assert all(a<b for a,b in zip(*bounds))
    for row,tag in zip(bounds,['secant-report','vertex-independent']):
        d=sum(row)
        assert 0<d<3
        ratio=top/(3-d)
        print(tag,'layers',*[dec(v) for v in row])
        print(tag,'D',d,dec(d),'M lower',ratio,dec(ratio),'passes nominal',d>=goal)
        print(tag,'D slack',dec(d-goal),'ratio slack',dec(ratio-F(13343,10000)))
    assert sum(bounds[0])>=goal and sum(bounds[1])>=goal
    assert sum(bounds[1]) == F(168140738644119571, UNIT)
    assert ratio == F(11335856000000000000,8495577784067641287)
    assert ratio > F("1.334324314145994120")
    print("PASS directed lower bounds for the specified continuous layer integral only")
    return sum(bounds[0]),sum(bounds[1]),ratio

if __name__=='__main__':
    main()
