"""Rational bounds for joint counts on the fixed fifth-to-quarter-root band."""
from fractions import Fraction as Q
from math import floor

from even_endpoint_packing import triple_volume_upper
from marked_sieve_bounds import log_bounds
from 反射分带扣减有理核验 import sieve_density

LOW, HIGH = Q(1, 5), Q(1, 4)
THETA, SPECTRAL = Q(153, 256), Q(7, 32)
D = Q("1.481663266")
TOTAL = Q("0.918284847")
UNIFORM = Q("6.86810005")
LOW_GAIN = Q(213830989, 10**10)
HIGH_GAIN = Q(16050413, 1250000000)


def shape_bounds():
    coeff = high = Q(0)
    for j in range(1, 25):
        if j % 2:
            coeff += Q(2, j)
        high += coeff/((j+1)*3**(j+1))
    high_upper = high + Q(1, 3**25)
    whole = triple_volume_upper()
    low_cap = (UNIFORM*(whole-high)-LOW_GAIN)/3
    high_cap = (UNIFORM*high_upper-HIGH_GAIN)/3
    # Both low factors: rectangle modulo permutation. Every remaining factor
    # has exponent >=1/2. Include diagonal cells with their half area.
    grid = 128
    step = (HIGH-LOW)/grid
    lower_sum = 0
    for i in range(grid):
        a = LOW + i*step
        for j in range(grid):
            b = LOW + j*step
            lower_sum += floor(10**12*step**2/((a+step)*(b+step)*(1-a-b)))
    two_low = Q(lower_sum, 2*10**12)
    single_cap = UNIFORM*(whole-high-two_low)/3
    assert low_cap < Q("0.585523") and high_cap < Q("0.332763")
    assert single_cap < Q("0.4900")
    return low_cap, high_cap, single_cap


def arbitrary_mark_bound():
    # Switch on the other two primes. Their shorter exponent can approach
    # 2/5; stop at the existing 25/128 break so that the residual slot fits.
    gain = Q(0)
    for left,right in [(Q(1,9),Q(1,6)),(Q(1,6),Q(25,128))]:
        width = (right-left)/512
        subtotal = 0
        for i in range(512):
            a,b = left+i*width, left+(i+1)*width
            new, _ = sieve_density((1-b)/(2*b))
            _, old = sieve_density((Q(1,2)-a)/a)
            subtotal += floor(10**9*max(0,new-old)/(4*b*b))
        gain += width*subtotal/10**9
    assert 8*(1-gain) < Q("6.94")
    return gain


def verify():
    low, high, single = shape_bounds()
    gain = arbitrary_mark_bound()
    log3,_ = log_bounds(Q(3), terms=20)
    _,log3_upper = log_bounds(Q(3), terms=20)
    # Incidence density log(4-5a)/(1-a) decreases on [1/5,1/4]:
    # its derivative has sign log(x)-(1+1/x), x=4-5a <=3.
    assert log3_upper<Q(4,3)
    incidence = Q("6.94")*log3_upper/(3*(1-LOW))
    # At the coarse cutoff the residual BV parameter is at least 6;
    # monotonicity permits using f_0(4)=log(3)/2.
    shallow = 8*log3
    assert shallow > Q("2.76")*incidence
    assert Q("6.94")*(THETA-LOW)*log3_upper/(4*(1-LOW)) < Q(".948")
    # The ordinary one-mark cap holds with alpha=1.001 and strict margins.
    s = 1-Q(1001,1000)*SPECTRAL/2
    arg = HIGH*(s-Q(5,2)*LOW)/(LOW*(s-Q(5,2)*HIGH))
    _,hi_log = log_bounds(arg,terms=16)
    rent=4*hi_log/(3*s)
    assert rent<Q(".91174") and s-Q(5,2)*HIGH>LOW
    band_harmonic,_=log_bounds(HIGH/LOW,terms=16)
    unconditional_gap=shallow*band_harmonic-rent
    assert unconditional_gap>Q("1.0494")
    # All-N obstruction if the original proportion is still at least 60%.
    threshold=Q(3,5)
    L=threshold*D-high
    two=L-single
    other_high=D-rent+two-high
    gap=Q("2.76")*(L+two)-rent
    assert two>Q(".0662") and other_high>Q(".303") and gap>Q(".806")
    slope_cost=(rent+single+2*high)/D-1
    assert slope_cost < Q(".394881")
    assert threshold-slope_cost > Q(".20511")
    assert 1-(rent+high)/D>Q(".16006")
    assert (rent+single+high)/D-1<Q(".17030")
    assert Q(".39")+1-(rent+single+high)/D>Q(".21970")
    # A real quarter-rough set exceeding these levels would pay the indicated
    # total budget, even if the low triples fill their previous upper cap.
    for target, cutoff in [(Q(3,5),Q(".9450")),(Q(1,2),Q("1.2511"))]:
        assert (low+high)/(low+cutoff)<target
    _,quarter_log_hi=log_bounds(4*THETA-1)
    assert 4*quarter_log_hi/(3*THETA)<Q(".73566")
    # Saturate the previous shape caps in a nonnegative measure, using only
    # the declared information. Upper/lower box masses differ by <= distortion.
    distortion=(1+Q(1,400))**2*(1+Q(1,200))
    volume_lower=triple_volume_upper()-Q(1,2**32)
    model_T=(UNIFORM*volume_lower-distortion*(LOW_GAIN+HIGH_GAIN+Q(53067,10**10)))/3
    model_M=Q("1.481664")
    assert model_T/model_M>Q(".6196874") and TOTAL<model_M
    print("low, high, one-low absolute caps",*(float(x) for x in [low,high,single]))
    print("switch gain, row cost, certified shallow ratio",float(gain),float(rent),float(shallow/incidence))
    print("if >=60%: two-low, genuine other outside, gap incidences",*(float(x) for x in [two,other_high,gap]))
    print("gap incidences already guaranteed without the 60% condition",float(unconditional_gap))
    print("loss in actual-M feedback O_high/M >= T3/M - cost",float(slope_cost))
    print("accounting model lower ratio",float(model_T/model_M))


if __name__=="__main__":
    verify()
