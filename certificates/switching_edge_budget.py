"""Rational integration bounds for the switched central three-factor count."""
from fractions import Fraction as Q

def log_upper(v):
    z=(v-1)/(v+1)
    assert 0<=z<1
    return 2*(z+z**3/3+z**5/5+z**7/(7*(1-z*z)))

def upper_sum(a,b,n=500):
    w=(b-a)/n
    total=0
    scale=10**11
    for j in range(n):
        left=a+j*w
        right=left+w
        def odds(x):
            lo=max(Q(1,5),2*x-1)
            return (x-lo)/lo
        # Apart from x=3/5, the odds are monotone on each of the two ranges used.
        logbound=log_upper(max(odds(left),odds(right)))
        lower_den=min(left*(1-left),right*(1-right))
        val=w*logbound/lower_den
        total+=-((-scale*val.numerator)//val.denominator)
    return Q(total,scale)

lo=upper_sum(Q(2,5),Q(87,200))
hi=upper_sum(Q(13,20),Q(2,3))
assert lo+hi< Q(11,250)*Q(2,5)   # log(3/2) > 2/5.
print('low',lo,'high',hi,'sum',lo+hi,'ratio upper', (lo+hi)*Q(5,2))
