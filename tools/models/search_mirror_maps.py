"""Search small polynomial maps for certified growing mirror collision sets, without prime-pair data."""
import json
from itertools import product
from math import gcd, isqrt


def certify(a,b,r):
    # P(x)+x = a*x*(x-r)*(x+r) identically. Every odd x satisfies P(x)=-x mod 8.
    if not a or r<1 or a*r*r+b+1 or (a+b+1)%8:
        return None
    if any(((a*x**3+b*x)+x)%8 or ((a*x**3+b*x)-x)%8==0 for x in (1,3,5,7)):
        raise ArithmeticError("invalid odd residue claim")
    return {"cubic":a,"linear":b,"integer_root":r,"bad_prime_divisors_of":2*abs(a*r),
            "target":"coordinate_collisions_only","unit_roots_per_good_odd_prime":2}


def central_crt(cert,primes):
    a,b,r=(cert[k] for k in ("cubic","linear","integer_root"))
    if certify(a,b,r)!=cert or len(set(primes))!=len(primes):
        raise ValueError("invalid certificate or repeated modulus")
    m=1
    roots=[0]
    for p in primes:
        if p<3 or any(p%q==0 for q in range(2,1+isqrt(p))) or gcd(p,2*a*r)!=1:
            raise ValueError("need distinct good odd prime moduli")
        inv=pow(m,-1,p)
        roots=[x+m*((v-x)*inv%p) for x in roots for v in (r,-r)]
        m*=p
    if m==1:
        raise ValueError("empty modulus")
    n=8*m
    lifted=[]
    for x in roots:
        z=3*m+(x-3*m)%m
        if not z%2:
            z+=m
        assert 3*m<z<5*m and gcd(z,n)==1 and (a*pow(z,3,n)+b*z+z)%n==0
        lifted.append(z)
    assert len(set(lifted))==2**len(primes)
    return n,lifted


def main():
    certificates=[]
    for a,b,r in product(range(-6,7),range(-6,7),range(1,5)):
        cert=certify(a,b,r)
        if cert is not None:
            certificates.append(cert)
    chosen=min(certificates,key=lambda c:(abs(c["cubic"])+abs(c["linear"]),c["integer_root"],c["cubic"]))
    checks=[]
    for ps in ((3,), (3,5), (3,5,7), (3,5,7,11)):
        n,roots=central_crt(chosen,ps)
        a,b=chosen["cubic"],chosen["linear"]
        actual={x for x in range(3*n//8,5*n//8+1) if gcd(x,n)==1 and (a*x**3+b*x+x)%n==0}
        assert actual==set(roots)
        checks.append([n,len(roots)])
    anchors=sorted({c["integer_root"] for c in certificates})
    # For anchor 1, N=8q (q odd prime), the only central unit roots are 4q+-1.
    # If q>3, one of the two is 0 mod 3, and both are larger than 3.
    failures=[]
    if anchors==[1]:
        for q in (5,7,11,101):
            for c in certificates:
                if gcd(q,c["bad_prime_divisors_of"])!=1:
                    continue
                n,roots=central_crt(c,(q,))
                assert sorted(roots)==[4*q-1,4*q+1] and any(x%3==0 for x in roots)
            failures.append([8*q,4*q-1,4*q+1])
    print(json.dumps({"formulas_tested":12*13,"certified":len(certificates),
                      "winner":chosen,"brute_force_N_and_counts":checks,
                      "distinct_anchor_values":anchors,"zero_pair_family_examples":failures,
                      "prime_lower_bound_proved":False},ensure_ascii=False,indent=2))


if __name__=="__main__":
    main()
