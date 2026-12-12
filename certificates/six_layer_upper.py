"""Two-sided rational bounds on a weighted positive part over the six-factor box."""
from __future__ import annotations

from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import ceil, comb, factorial, floor, prod

from rough_weight_search import DEGREES, HI, cell_integrals, dot, max_product_upper


AFFINE_SCALE = 10**9
MASS_SCALE = 10**14


@cache
def affine_term(mesh, r, k, s, weights, n=6):
    """Bounds for a signed subset term as affine functions of x=sum y_i in the subset."""
    left, right = max(0,r+k-n), min(k,r)
    center = Q(k*r,n)
    base = 1-Q(2,mesh)*(s+center)
    low0 = low1 = high0 = high1 = Q(0)
    for j,w in zip(DEGREES,weights,strict=True):
        weight = (-1)**k*w
        at_center = max(0,base)**j
        slope = -Q(2*j,mesh)*base**(j-1) if base > 0 else Q(0)
        tangent = (at_center-slope*center,slope)
        if left == right:
            chord = tangent = (at_center,Q(0))
        else:
            a = max(0,1-Q(2*(s+left),mesh))**j
            b = max(0,1-Q(2*(s+right),mesh))**j
            chord_slope = (b-a)/Q(right-left)
            chord = (a-left*chord_slope,chord_slope)
        lower,upper = (tangent,chord) if weight >= 0 else (chord,tangent)
        low0 += weight*lower[0]
        low1 += weight*lower[1]
        high0 += weight*upper[0]
        high1 += weight*upper[1]
    return (floor(AFFINE_SCALE*low0), floor(AFFINE_SCALE*low1),
            ceil(AFFINE_SCALE*high0), ceil(AFFINE_SCALE*high1))


@cache
def slice_volume(r, n=6):
    return sum((-1)**i*comb(n,i)*Q((r-i)**(n-1),factorial(n-1)) for i in range(r))


def positive_mass(weights, mesh=60, cap=HI, n=6):
    weights = tuple(map(Q,weights))
    low_total = high_total = count = 0
    subsets = [indices for k in range(n+1) for indices in combinations(range(n),k)]
    for box,r,repeats,values in cell_integrals(mesh,cap,n):
        low0 = high0 = 0
        low_slopes,high_slopes = [0]*n,[0]*n
        for indices in subsets:
            k = len(indices)
            s = sum(box[i] for i in indices)
            a,b,c,d = affine_term(mesh,r,k,s,weights,n)
            low0 += a
            high0 += c
            for i in indices:
                low_slopes[i] += b
                high_slopes[i] += d
        low = Q(low0 + sum(sorted(low_slopes)[:r]),AFFINE_SCALE)
        high = Q(high0 + sum(sorted(high_slopes)[-r:]),AFFINE_SCALE)
        vol = slice_volume(r,n)
        integral = dot(values,weights)
        if not low*vol <= integral <= high*vol:
            raise ArithmeticError("affine bounds disagree with exact cell integral")
        if high <= 0:
            positive_upper = Q(0)
        elif low >= 0:
            positive_upper = integral
        else:
            positive_upper = high*(integral-low*vol)/(high-low)
        # The log-product is concave. A minimum occurs at a 0/1 vertex.
        # Assigning the r increments to the largest lower endpoints minimizes the product.
        product_min = prod(b+int(i>=n-r) for i,b in enumerate(box))
        lower_mass = mesh*max(Q(0),integral)/(repeats*max_product_upper(box,mesh))
        upper_mass = mesh*positive_upper/(repeats*product_min)
        if not 0 <= lower_mass <= upper_mass:
            raise ArithmeticError("invalid positive-part enclosure")
        low_total += floor(MASS_SCALE*lower_mass)
        high_total += ceil(MASS_SCALE*upper_mass)
        count += 1
    return Q(low_total,MASS_SCALE),Q(high_total,MASS_SCALE),count


def high_even_upper(weights):
    """Bound layers 12,14,16,18 at t_i>=1/20 by grouping their largest exponents."""
    a,b,c,d = map(Q,weights)
    # For z in [0,1], 0 <= P(z) <= a*z. The upper estimate uses
    # b+c*u+d*u² <= 0 (negative leading coefficient and negative discriminant).
    if not (a > 0 and b < 0 and c > 0 and d < 0 and c+d <= 0 and a+b+c+d >= 0
            and c*c < 4*b*d):
        raise ValueError("polynomial sign conditions for the high layers failed")
    lo = Q(1,20)
    bounds = {}
    for n in (12,14,16,18):
        width = 1-n*lo
        envelope = a*sum(comb(n,k)*max(Q(0),1-2*k*lo) for k in range(0,n+1,2))
        prev = reciprocal = Q(0)
        for i in range(1,17):
            delta = width*Q(i,16)
            # Exact CDF of the maximum coordinate on the translated uniform simplex.
            cdf = sum((-1)**k*comb(n,k)*max(Q(0),1-k*delta/width)**(n-1)
                      for k in range(n+1))
            mass = cdf-prev
            prev = cdf
            if mass < 0:
                raise ArithmeticError("simplex cap volume decreased")
            if mass == 0:
                continue
            saturated = width//delta
            product_min = ((lo+delta)**saturated * (lo+width-saturated*delta)
                           * lo**(n-1-saturated))
            reciprocal += mass/product_min
        if prev != 1:
            raise ArithmeticError("cap bands do not cover the layer")
        bounds[n] = envelope*reciprocal*width**(n-1)/(factorial(n)*factorial(n-1))
    return bounds
