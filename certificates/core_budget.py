from fractions import Fraction as Q

def log_bounds(x):
    z = (x-1)/(x+1)
    if not 0 <= z < 1:
        raise ValueError(x)
    value = 2*sum(z**(2*j+1)/(2*j+1) for j in range(8))
    return value, value + 2*z**17/(17*(1-z*z))

def exterior(lo, hi):
    unit = Q(1, 15000)
    bounds = [Q(0), Q(0)]
    for left, right in [(Q(2,5),lo),(hi,Q(2,3))]:
        steps = (right-left)/unit
        assert steps.denominator == 1
        for j in range(int(steps)):
            a=left+j*unit
            b=a+unit
            def ratio(u):
                t=max(Q(1,5),2*u-1)
                return (u-t)/t
            lower_log=log_bounds(min(ratio(a),ratio(b)))[0]
            upper_log=log_bounds(max(ratio(a),ratio(b)))[1]
            products=[a*(1-a),b*(1-b)]
            # Each interval lies wholly on one side of 1/2.
            bounds[0]+=unit*lower_log/max(products)
            bounds[1]+=unit*upper_log/min(products)
    return bounds

def test():
    num=Q(6877,1000)/3
    den=Q(148035,100000)
    overall=Q(4061,10000)
    low,high=exterior(Q(43,100),Q(653,1000))
    remainder = Q(3,10)-num*high/den
    model_cap = (overall-low)/(1+overall)
    # The upper expression increases in the full three-factor volume for fixed exterior.
    assert remainder>Q(2803,10000)
    assert model_cap<Q(2800,10000)
    print('外围体积', float(low), float(high))
    print('剩余预算严格大于', float(remainder))
    print('纯奇模型中段比例严格小于', float(model_cap))

if __name__ == '__main__':
    test()
