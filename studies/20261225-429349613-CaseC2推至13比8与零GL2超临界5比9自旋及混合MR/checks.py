"""Independent checks on the CRT, the local spin bias and the smooth branches."""
from fractions import Fraction as F
from math import gcd, lcm


def crt():
    hits = 0
    for N in (210, 2310, 44100):
        for d in range(3,65,2):
            for e in range(3,65,2):
                if gcd(d*e,N) != 1:
                    continue
                g = gcd(d,e)
                x,y = d//g,e//g
                g1 = g
                while gcd(g1,y)>1:
                    g1 //= gcd(g1,y)
                A,B = g1*x,(g//g1)*y
                assert gcd(A,B)==1 and A*B==lcm(d,e)
                for u in (1,13,17,25,29,37):
                    v = u+4*g
                    if gcd(u,d)*gcd(v,e) != 1:
                        continue
                    w = (N*B*pow(u*B,-1,A)+N*A*pow(v*A,-1,B))%(A*B)
                    assert (u*w-N)%d == (v*w-N)%e == 0
                    phase = F(N,u*A*B)+F(N*(u*pow(v,-1,B)-1)*pow(A,-1,u*B),u*B)
                    assert (phase - F(w,A*B)).denominator==1
                    hits += 1
    assert hits > 100
    print(f"CRT and reciprocal phases: {hits}",flush=True)


def spin():
    # Fix N=4^4 and v=N mod 3. Sum truncated local factors using all unit residues.
    q = 3**5
    N = 4**4
    units = [u for u in range(q) if u%3]
    count = len(units)*(q//3)
    mass = [0]*6
    for u in units:
        for v in range(N%3,q,3):
            m = N-u*v
            for j in range(6):
                if m%3**j == 0:
                    mass[j] += (1 if u%3==1 else -1)**j
    all_terms = F(sum(mass),count)+F(mass[-1],count)*F(1,2)
    even_terms = F(sum(mass[::2]),count)+F(mass[-2],count)*F(1,8)
    assert all_terms/even_terms==F(28,19)
    print("Triadic factor from finite residue counts and geometric tails passed",flush=True)


def branches():
    for u,v in ((1,2),(2,3),(3,5)):
        for g in range(1,7):
            for x in range(1,50):
                for y in range(1,50):
                    N = 60
                    if v*x-u*y != (v-u)*N:
                        continue
                    a = (N-x)%g==(N-y)%g==0
                    b = (N-x)%(g*u)==0 and (N-y)%(g*v)==0
                    assert a == b
    assert 2*17-14 == 20 and (20-17)%2 != 0
    m1,m2,v = F(13,16),F(13,16),F(1,8)
    w,h,t = 1-m1,m2-m1+v,1-m2-v
    assert h == w-t and h>3*w-F(1,2)
    assert max(2*w-F(1,2)+t/2,w-F(1,4)+t/2) == -F(1,32)
    # Truncated divisor convolution gives 16 at n=30 instead of 27.
    total = short = 0
    for a in range(1,31):
        for b in range(1,31):
            if 30%(a*b)==0:
                total += 1
                short += a<=4
    assert (total,short)==(27,16)
    print("Congruence, conditional margins and divisor truncation passed",flush=True)


if __name__ == "__main__":
    crt()
    spin()
    branches()
