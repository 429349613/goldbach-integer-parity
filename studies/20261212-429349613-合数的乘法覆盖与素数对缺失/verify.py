"""Exact integer checks for multiplicative coverage."""
from __future__ import annotations
import importlib.util, json
from itertools import combinations_with_replacement
from math import ceil, isqrt, log
from pathlib import Path

HERE = Path(__file__).resolve().parent

def load(path):
    spec = importlib.util.spec_from_file_location("fixture", path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def primes(y):
    return {n for n in range(2, y+1) if all(n % d for d in range(2,isqrt(n)+1))}

def sieve(y):
    t = bytearray(b'\1')*(y+1)
    t[:2] = b'\0\0'
    for p in range(2,isqrt(y)+1):
        if t[p]:
            t[p*p::p] = bytes(1+(y-p*p)//p)
    return {i for i, yes in enumerate(t) if yes}

def euler(s, y):
    # Add generators successively. Ascending argument permits repetition.
    a = [1,1]+[0]*(y-1)
    a[0] = 0
    for g in sorted(s):
        assert g >= 2
        for m in range(1, y//g+1):
            a[g*m] += a[m]
    return a

def brute(s,m,least=2):
    if m==1:
        return 1
    return sum(brute(s,m//d,d) for d in range(least,m+1) if m%d==0 and d in s)

def inspect(s, p, x, q, a):
    y = q*x
    pre = {i for i in p if i<=x}
    d = pre-s
    adds = {i for i in s-p if i<=y and i%q==0}
    rescued = sum(q*i in s for i in d)
    assert all(a[q*i]==(q*i in s)+int(q in s and i in s) for i in pre)
    all_h = sum(a[q*n]==0 for n in range(2,x+1))
    p_h = sum(a[q*i]==0 for i in pre)
    b = sum(a[q*i]!=1 for i in pre)
    p_s = sum(1-a[q*i] for i in pre)
    total = sum(i<=y for i in s)-sum(i<=y for i in p)
    red = sum(sum(i<=y and i%q==k for i in s)-sum(i<=y and i%q==k for i in p)
              for k in range(1,q))
    assert len(adds)==total-red+int(q<=y and q not in s)
    assert all_h>=p_h>=len(d)-rescued>=len(d)-len(adds)
    assert b>=p_h
    c = sum(q*i in s for i in pre)
    assert p_s==(len(d) if q in s else len(pre))-c
    if q in s:
        assert p_h==len(d)-rescued
    return dict(q=q,anchor=q in s,D=len(d),A=len(adds),rescued=rescued,
                semiprime_holes=p_h,semiprime_defects=b,semiprime_signed_loss=p_s,
                H=all_h,all_signed_loss=sum(1-a[q*n] for n in range(2,x+1)))

def pairs(s,n):
    return sum(n-k in s for k in s if k<=n-2)

def small():
    y=12; p=primes(y)
    for mask in range(1<<(y-1)):
        s={n for n in range(2,y+1) if mask>>(n-2)&1}; a=euler(s,y)
        assert all(a[n]==brute(s,n) for n in range(1,y+1))
        for q in (2,3,5):
            inspect(s,p,y//q,q,a)
        for n in range(4,y+1,2):
            if pairs(s,n)==0:
                assert sum(i<=n for i in p-s)>=(pairs(p,n)+int(n//2 in p))//2
    return dict(generator_sets=1<<(y-1),bound=y,aux=[2,3,5])

def panel(s,p,n,x,label):
    qs=(2,3); a=euler(s,max(qs)*x)
    rp,rs=pairs(p,n),pairs(s,n)
    assert label=="true" or rs==0
    out=[inspect(s,p,x,q,a) for q in qs]
    if rs==0:
        for row in out:
            assert row['H']+row['A']>=(rp+int(n//2 in p))//2  # n<=x
    completed=None
    if 2 not in s and not any(k%2==0 for k in s):
        # Adding 2 does not change any even target >4 in an all-odd set.
        t=s|{2}; assert n>4 and pairs(t,n)==rs
        completed=inspect(t,p,x,2,euler(t,2*x))
        assert completed["semiprime_holes"]==completed["D"]
    if label=="CRT35":
        assert all(a[2*i]-1==int(i in s)-int(i in p) for i in range(2,x+1))
        assert out[0]["all_signed_loss"]==0 and out[0]["H"]==627
    return dict(model=label,N=n,X=x,r_p=rp,r_s=rs,rows=out,add_two_control=completed)

def crt35(p,n):
    s=p.copy(); t=ceil(log(n)**2); edit=0
    for a in (0,1):
        rr=list(range(n//2+1+(a-n//2-1)%2,n+1,2))
        blocks=[rr[i:i+t] for i in range(0,len(rr),t)]
        if len(blocks)>1 and len(blocks[-1])<t:
            tail=blocks.pop(); blocks[-1]+=tail
        for block in blocks:
            ds=[i for i in block if i in p and n-i in p]
            cs=[i for i in block if i%3==0 and (n-i)%5==0 and n-i>5]
            assert len(ds)<=len(cs)
            for old,new in zip(ds,cs):
                assert new not in p and n-new not in p
                s.remove(old); s.add(new); edit+=1
    assert edit==627
    return s

def controls():
    rows=[]
    for n in (10004,100004):
        p=sieve(3*n)
        rows.append(panel(p,p,n,n,"true"))
        if n==100004:
            rows.append(panel(crt35(p,n),p,n,n,"CRT35"))
    return rows

def bohr():
    m=load(HERE.parent/"20261212-429349613-相对均值分布与零密度和集"/"verify.py")
    rows=[]; s0=m.model(3*16384); p0=sieve(3*16384)
    for x in (256,1024,4096,16384):
        s={v for v in s0 if v<=3*x}; p={v for v in p0 if v<=3*x}
        orig={v for v in s if v<=x}
        total=sum(1<<v for v in orig); mask=0
        for v in orig: mask |= total<<v
        zeros=[n for n in range(x//2,x+1,2) if mask>>n&1==0]
        # First missing even, no selection by probe size.
        rows.append(panel(s,p,zeros[0],x,"bohr") | dict(missing_even=len(zeros)))
    assert [r["missing_even"] for r in rows]==[33,130,515,2181]
    return rows

def counterexamples():
    repair=[]
    for n in (6,10,34,100,202,1004):
        x=2*n; p=sieve(2*x)
        d={i for i in p if 2*i>=n and n-i in p}; assert 2 not in d
        s=(p-d)|{2*r for r in d}|{r*t for r,t in combinations_with_replacement(d,2) if r*t<=2*x}
        a=euler(s,2*x); row=inspect(s,p,x,2,a)
        assert row['H']==row['semiprime_defects']==pairs(s,n)==0
        assert len(d)==(pairs(p,n)+int(n//2 in p))//2
        repair.append(dict(N=n,deleted=len(d),r_p=pairs(p,n),X=x,H=row['H']))
    signed=[]
    for x in (100,1000,10000,100000):
        p=sieve(5*x); s=(p-{3})|{4,9}; a=euler(s,5*x)
        for n in range(1,x+1):
            u=n; v=0; t=0
            while u%3==0: u//=3; v+=1
            while u%2==0: u//=2; t+=1
            assert a[5*n]==a[n]==(0 if v%2 else 1+t//2)
        signed.append(dict(X=x,signed_diff=sum(a[5*i]-1 for i in range(1,x+1)),
                           holes=sum(a[5*i]==0 for i in range(1,x+1))))
    return dict(prescribed_target=repair,signed_blind=signed)

def main():
    result=dict(small=small(),bohr=bohr(),controls=controls(),counterexamples=counterexamples())
    assert result==json.loads((HERE/"finite-checks.json").read_text(encoding="utf-8"))
    print("Passed: 2,048 generator sets, four Bohr samples, two prime controls,")
    print("one CRT exchange, six finite repairs and four signed controls.")

if __name__=="__main__":
    main()
