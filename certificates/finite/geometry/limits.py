"""SV-75 polygon arithmetic and SV-81 finite counterchecks.

No database, manuscript, log or line numbers are inputs.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor


def polygon75():
    def area_ratio(vs):
        return abs(sum(x*y2-y*x2 for (x,y),(x2,y2) in zip(vs,vs[1:]+vs[:1])))
    a,b,c,d=(F(1,2),F(281,448)),(F(57,112),F(277,448)),(F(1039,1904),F(4303,7616)),(F(249,448),)*2
    assert sum(a)==sum(b)==F(505,448)>F(9,8)
    assert min(map(sum,[a,b,c,d]))==F(8459,7616)
    assert sum(d)==F(249,224)>F(10,9)
    assert all(29*x+20*y==F(217,8) for x,y in (b,c))
    assert all(10*x+11*y==F(747,64) for x,y in (c,d))
    afe=area_ratio([(0,0),(0,1),(F(1,2),1),a,b,c,d])
    jam=area_ratio([(F(1,2),1),(F(105,208),1),(F(1,2),F(127,128))])
    assert afe==F(2582991,3411968) and jam==F(1,26624)
    assert afe+jam==F(33580549,44355584)
    assert F(127,128)>a[1]
    assert 1-(1-F(153,256))**2==F(54927,65536)
    assert 1-F(3,2)*F(153,256)==F(53,512)
    aie=[(0,0),(0,1),(F(2,5),F(4,5)),(F(6,13),F(8,13)),(F(20,41),F(24,41)),(F(1,2),F(9,16)),(F(10,19),)*2]
    assert area_ratio(aie)==F(244783,405080)
    tri=[(F(1,2),F(9,16)),(F(41,81),F(5,9)),(F(26,51),F(28,51))]
    assert area_ratio(tri)+F(457,608)==F(1887905,2511648)
    print('75-P',afe,jam,afe+jam,area_ratio(aie),area_ratio(tri))


def budget81(base, gains, sub, e3, e4, e5, k_upper, k_other):
    '''Combine full rational component bounds before any display rounding.'''
    assert len(gains) == 4
    assert all(isinstance(v, F) for v in (base, *gains, sub, e3, e4, e5, k_upper, k_other))
    assert min(base, *gains, sub, e3, e4, e5) >= 0 and e5 == 0
    assert F(117, 500) > F(5, 24) and F(1,6) + 4*F(117,500) > 1
    total = base + sum(gains)
    costs = e3 + e4 + e5
    lower = total - sub - k_upper*costs
    other = total - sub - k_other*costs
    lo, hi = (base, *gains), (e3, e4, e5)
    assert [floor(v*10**6) for v in lo] == [2704848, 399163, 3850, 21869, 22347]
    assert [ceil(v*10**6) for v in hi] == [400788, 8132, 0]
    assert total >= F('3.15207943') and sub <= F('0.89890002') and costs <= F('.40891863')
    assert lower >= F('.871578') and other >= F('.846896')
    assert F('3.15207943') - F('0.89890002') - k_upper*F('.40891863') >= F('.871578')
    assert F('3.15207943') - F('0.89890002') - k_other*F('.40891863') >= F('.846896')
    assert F('3.152079') - F('.898901') - k_upper*F('.408919') < F('.871578')
    print('SV81 fixed-window model, exact S, sub, E:', total, sub, costs)
    print('SV81 exact conditional lower values:', lower, other)
    print('SV81 decimal diagnostics:', *(f'{float(v):.12f}' for v in (total, sub, costs, lower, other)))
    return total, lower


def rounding81():
    # log(1.94) = 2 atanh(47/147), truncated after 24 odd terms.
    t = F(47, 147)
    lower = 2*sum(t**(2*i+1)/(2*i+1) for i in range(24))
    upper = lower + 2*t**49/(49*(1-t*t))
    assert F('2.704848') < 12*lower/F('2.94') < 12*upper/F('2.94') < F('2.704849')


def counter81():
    # A=3, H=ceil(N/log^3(N)). For N=2^k, log N >= k/2, log N <= k.
    # C0 >= product_{m>=2}(1-m^-2)=1/2. Therefore U >= N/(2k^2).
    # In a window containing at most H+1 candidate p the ratio is at most:
    for k in (32,64,256,1024):
        bound=F(16,k)+F(4*k*k,2**k)
        assert bound<F('0.871578')
        print('81-window k',k,'upper',float(bound))
    # At length H=N/2 the length-scaled denominator is exactly U.
    for n in (40014, 60666, 200004):
        assert 2*F(n, 2)/n == 1
        assert 4*((n+3)//4) >= n and 4*(3*n//4) <= 3*n
    # A_kill: exact small counterexample with the advertised theta and t.
    def om(n):
        z,i=0,2
        while i*i<=n:
            while n % i == 0:
                z += 1
                n //= i
            i+=1
        return z+int(n>1)
    primes=[p for p in range(256,513) if om(p)==1]
    us=[u for u in range(2,129) if om(u)%2==0]
    seq={p*u for p in primes for u in us}
    assert len(seq)==len(primes)*len(us)==2494
    assert max(seq)<=65536<2**20//4
    assert sum(x%2==0 for x in seq)==1419!=len(seq)//2
    assert not any(a%127==0 for a in seq)
    assert all(any(a%p==0 for p in range(2,33)) for a in seq)
    print('81-A: N=2^20, theta=.6, t=.25, size',len(seq),'counts d=2,127',sum(x%2==0 for x in seq),0)
    # Without a t condition, the same construction can also have a rough survivor.
    assert 11**2<=2**9 and om(11**2)==2 and min(p for p in range(2,258) if (257*11**2)%p==0)==11>2**3
    def ratio(u, v):
        return 2*(1-v)*(1-2*u)/(1-u-v)**2
    x=F(1,1000)
    assert ratio(x,x)==F(999,499)<F('2.02')
    assert ratio(F(1,4),F(1,2))==8
    # On [0,25/128] the two discarded affine caps are above (1+x)/2.
    for t in (F(0),F(25,128)):
        assert (32-34*t)/39>=(1+t)/2 and F(57,64)-3*t/2>=(1+t)/2
        assert 2*(1-t)/((1+t)/2-t)==4
    for t in (F(25,128),F(1,2)):
        assert (32-34*t)/39>=F(57,64)-3*t/2
    assert 2*(1-F(1,4))/(F(57,64)-F(5,2)*F(1,4))==F(96,17)
    print('81-BV: ratio',ratio(x,x),'limit at x=1/4:',8,'plateau 4 preserved')
    # Continuous a,b identity, tested over an exact signed grid.
    for u,v in product(range(-12,13),repeat=2):
        a,b=F(u,3),F(v,3)
        assert (a+b)**2+4*b-4*(1+a)*b==(a-b)**2


def fixed_window_costs():
    """Directed inputs from the 108-bin SV-81 calculation.

    The topic verifier recomputes the integrals. Here we check the rational
    combination independently, including the loss from inward rounding.
    """
    base = F(33810610784127, 12500000000000)
    gains = (F(3991637573701, 10000000000000),
             F(24066461448912560501489, 6250000000000000000000000),
             F(546726905320743318397059, 25000000000000000000000000),
             F(1117355312153969263348951, 50000000000000000000000000))
    sub = F(8989000167624011642415993, 10000000000000000000000000)
    e3 = F(40078726677385490522713, 100000000000000000000000)
    e4 = F(4065679043848725207387, 500000000000000000000000)
    return base, gains, sub, e3, e4, F(0)


def downstream70():
    """Outward inputs. The six-mark verifier must establish their applicability."""
    two_k = F('6.75734042')
    assert two_k == 2 * F('3.37867021')
    versions = ((F('5.20572725'), F('.473468914618'), F('.743110'), F('2.0063366')),
                (F('5.20025515'), F(396966088350619,838252800000000), F('.743782'), F('2.000224')))
    def log_interval(x):
        t = (x-1)/(x+1)
        assert F(0) < t < F(1)
        lower = 2*sum(t**(2*i+1)/(2*i+1) for i in range(24))
        return lower, lower + 2*t**49/(49*(1-t*t))
    for l, j, b, bound in versions:
        assert l-two_k*j > bound
        assert l-two_k*(j+log_interval(1/b)[1]) > 0
        print('SV70 conditional D/H:', l-two_k*j, 'b =', b)
    lo, hi = log_interval(F(53, 47))
    assert F('.811856') < two_k*lo < two_k*hi < F('.811857')


def check():
    downstream70()
    entries = fixed_window_costs()
    s, lower = budget81(*entries, F('3.37867021'), F('3.439028'))
    assert s == F(157603971819399756384154981, 50000000000000000000000000)
    assert lower == F(5447364021823135281742961547001, 6250000000000000000000000000000)
    # Sensitivity to a further 10^-7 change in K.
    assert lower - F('.0000001')*(entries[3]+entries[4]) > F('.871578')
    polygon75()
    counter81()
    rounding81()


if __name__ == '__main__':
    check()
