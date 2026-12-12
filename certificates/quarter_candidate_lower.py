"""Rational checks on continuous Buchstab exponents for each large even N."""
from fractions import Fraction as Q
from math import floor

from low_band_joint_capacity import D, arbitrary_mark_bound
from marked_sieve_bounds import log_bounds


def logs(x):
    return log_bounds(x, terms=32)


def switch_lower():
    K = Q('6.94')
    assert 8*(1-arbitrary_mark_bound()) < K
    omega = Q('.568')
    assert logs(1/omega)[1] < omega
    k = K*omega/2
    j = 2*logs(2/k)[0]-2+k
    assert 0 < j < k
    # Integrate the half-height portion of the positive strip above b=D'/2.
    above = j/2*logs(2*k/(2*k-j/2))[0]
    # Below that zero, integrate only the improvement over the old positive
    # lower function. Its primitive increases on [x0,1/2].
    x0 = k/(2+k)
    below = Q(0)
    for i in range(64):
        left = x0+(Q(1,2)-x0)*i/64
        right = x0+(Q(1,2)-x0)*(i+1)/64
        gain = 2*logs(left*(1-x0)/(x0*(1-left)))[0]-k*(1/x0-1/left)
        cell = max(0,gain)*logs(right/left)[0]
        below += Q(floor(cell*10**17),10**17)
    s = Q(57,64)
    weight = Q(2,3)*logs(Q(5,4))[0]/(s-Q(1,2))
    # b = d*xi/(1+xi), D'=d/(1+xi), c0=D'*k/(2+k).
    xmax = k/(2*k-j/2)
    dmin,dmax = s-Q(5,8),s-Q(1,2)
    assert dmin/(1+xmax)*k/(2+k)>Q(1,13)
    assert dmax*xmax/(1+xmax)<Q(1,6)
    assert 1-Q(1,4)-Q(1,6)-Q(1,6)>2*Q(1,6)
    assert dmax/(1+x0)/2<Q(1,6)
    return weight*(above+below)


def verify():
    s = Q(57,64)
    arg = Q(5,4)*(s-Q(1,2))/(s-Q(5,8))
    rent = 4*logs(arg)[1]/(3*s)
    rebate = switch_lower()
    assert rebate>Q('0.0000001947')
    assert D-rent+rebate>Q('.57023454')
    # Idealised ordinary tree plus ONE switch on the third marked factor.
    theta = Q(153,256)
    plain = 4*logs(4*theta-1)[1]/(3*theta)
    kmin = Q('6.94')/4
    jmax = 2*logs(2/kmin)[1]-2+kmin
    xmin = kmin/(2+kmin)
    xmax = kmin/(2*kmin-jmax)
    measure = Q(2,3)/theta*logs(Q(5,4)*(theta-Q(1,5))/(theta-Q(1,4)))[1]
    extra = measure*jmax*logs(xmax/xmin)[1]
    assert plain+extra<Q('.736268')
    # Previously exhibited nonnegative shape model, all remaining mass in primes.
    model_m, high = Q('1.481664'), Q('.332763')
    model_q_upper = model_m*(1-Q('.6196874'))+high
    assert model_q_upper < Q('.89627')
    low, target = Q('.585523'),Q('.9450')
    assert (low+high)/(low+target)<Q(3,5)
    for label,x in [('band loss',rent),('switched credit',rebate),
                    ('Q/U lower',D-rent+rebate),('ordinary comparison',plain),
                    ('one-switch comparison',plain+extra),('old model Q/U upper',model_q_upper)]:
        print(f'{label:26s} {float(x):.12f}')


if __name__=='__main__':
    verify()
