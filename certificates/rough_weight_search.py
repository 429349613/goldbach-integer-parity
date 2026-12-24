"""Search four short-divisor moments, then certify or reject each candidate exactly.

Python 3, standard library. See 20261212-429349613-七阶短除数权的搜索与六层复核.md.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
import json
from math import comb, factorial, lcm, prod

from six_pollution_family import moment


DEGREES = (1, 3, 5, 7)
LO, HI = Q(1, 20), Q(1, 3)


def dot(row, weights):
    return sum(x*y for x, y in zip(row, weights, strict=True))


def ordered_parts(total, n, lo, hi):
    """Nondecreasing integer n-tuples of this sum, with inclusive bounds."""
    if n == 1:
        if lo <= total <= hi:
            yield (total,)
        return
    for i in range(max(lo, total-(n-1)*hi), min(hi, total//n)+1):
        for rest in ordered_parts(total-i, n-1, i, hi):
            yield (i, *rest)


def triple_budget(j):
    """Prime contribution plus ordered integral K_j/(abc) over min(a,b,c)>=1/5."""
    total = Q(1)
    lo, width = Q(1, 5), Q(2, 5)
    for i in range(1, j-1, 2):
        for k in range(1, j-i, 2):
            h = j-i-k
            coefficient = Q(4*factorial(j), 6*factorial(i)*factorial(k)*factorial(h))
            for a, b, c in product(range(i), range(k), range(h)):
                degree = a+b+c
                term = comb(i-1,a)*comb(k-1,b)*comb(h-1,c)
                term *= lo**(j-3-degree) * width**(degree+2)
                term *= Q(factorial(a)*factorial(b)*factorial(c), factorial(degree+2))
                total += coefficient*term
    return total


def whole_box_integral(j, cap=HI, n=6):
    """Compute the labelled integral independently of the mesh via inclusion-exclusion."""
    total = Q(0)
    for flagged in range(n+1):
        width = 1-n*LO-flagged*(cap-LO)
        if width <= 0:
            break
        for k in range(n+1):
            for a in range(max(0,k+flagged-n), min(k,flagged)+1):
                count = comb(n,flagged)*comb(flagged,a)*comb(n-flagged,k-a)
                base = k*LO+a*(cap-LO)
                total += (-1)**(flagged+k)*count*width**(n-1)/factorial(n-1)*moment(k,j,base,width,n)
    return total


def cell_term(mesh, r, k, subset_sum, j, n=6):
    """Cell integral in mesh units of one unsigned truncated subset power."""
    total = Q(0)
    for a in range(min(k,r-1)+1):
        for b in range(min(n-k,r-1-a)+1):
            free = r-a-b
            base = Q(subset_sum+a,mesh)
            total += ((-1)**(a+b)*comb(k,a)*comb(n-k,b)*Q(free**(n-1),factorial(n-1))
                      * moment(k,j,base,Q(free,mesh),n))
    return total


def max_product_upper(box, mesh):
    """Maximize product at fixed sum with the six upper bounds in mesh units."""
    remaining, active, fixed = mesh, len(box), 1
    for lower in box:
        upper = lower+1
        if upper*active >= remaining:
            break
        fixed *= upper
        remaining -= upper
        active -= 1
    return fixed * Q(remaining, active)**active


def cell_integrals(mesh, cap=HI, n=6):
    """Yield each ordered box and its four labelled integrals in mesh coordinates."""
    if mesh <= 0 or (mesh*LO).denominator != 1 or not 2 <= n < 20:
        raise ValueError("need 2 <= n < 20 and a positive mesh aligned to the lower cutoff")
    if not LO < cap <= 1 or (mesh*cap).denominator != 1:
        raise ValueError("the upper cutoff must be a mesh boundary between 1/20 and 1")
    lo, hi = mesh//20, int(mesh*cap)-1
    summed = [Q(0)]*len(DEGREES)
    for r in range(1,n):
        # Cache one-subset integrals. They depend only on subset size and sum.
        table = {(j,k,s): (-1)**k*cell_term(mesh,r,k,s,j,n)
                 for j in DEGREES for k in range(n+1)
                 for s in range(k*lo, min(k*hi,mesh-r)+1)}
        denominator = lcm(*(x.denominator for x in table.values()))
        scaled = {key: int(value*denominator) for key,value in table.items()}
        for box in ordered_parts(mesh-r,n,lo,hi):
            subsets = [(k,sum(xs)) for k in range(n+1) for xs in combinations(box,k)]
            values = [sum(scaled[j,k,s] for k,s in subsets) for j in DEGREES]
            repeats = prod(factorial(m) for m in Counter(box).values())
            label_weight = Q(factorial(n), mesh**(n-1) * denominator * repeats)
            for i,v in enumerate(values):
                summed[i] += label_weight*v
            yield box, r, repeats, tuple(Q(v,denominator) for v in values)
    if summed != [whole_box_integral(j,cap,n) for j in DEGREES]:
        raise ArithmeticError("partition failed the independent whole-box integral check")


@cache
def cell_rows(mesh):
    rows = []
    for box, _, repeats, values in cell_integrals(mesh):
        weight = Q(mesh,repeats)/max_product_upper(box,mesh)
        rows.append(tuple(weight*v for v in values))
    return rows


def mesh_triples():
    # Scaling by 30^7 makes all four columns integer and permits exact screening.
    return [tuple(30**7 - sum((30-2*x)**j for x in triple)*30**(7-j) for j in DEGREES)
            for triple in ordered_parts(30,3,6,18)]


def bernstein_range(weights, vertices):
    """Exact lower and upper Bernstein bounds on a triangle."""
    top = max(DEGREES)
    controls = []
    for a in range(top+1):
        for b in range(top-a+1):
            counts = (a,b,top-a-b)
            power_sums = [Q(0)]*(top+1)
            for axis in range(3):
                # Coefficients of prod_i (1 + (1-2*v_i[axis])*z)^counts[i].
                coeffs = [Q(1)]
                for count, vertex in zip(counts,vertices):
                    x = 1-2*vertex[axis]
                    for _ in range(count):
                        coeffs = [left+x*right for left,right in zip(coeffs+[0],[0]+coeffs)]
                for j in DEGREES:
                    power_sums[j] += coeffs[j]/comb(top,j)
            value = sum(w*(1-power_sums[j]) for w,j in zip(weights,DEGREES))
            controls.append(value)
    return min(controls), max(controls)


def bernstein_upper(weights, vertices):
    return bernstein_range(weights, vertices)[1]


def triangle_check(weights, depth=4):
    lo, hi = Q(1,5), Q(3,5)
    root = ((hi,lo,lo),(lo,hi,lo),(lo,lo,hi))
    pending = [(root,0)]
    worst = None
    while pending:
        vertices, level = pending.pop()
        bound = bernstein_upper(weights,vertices)
        if bound <= -7:
            worst = bound if worst is None else max(worst,bound)
        elif level >= depth:
            return None
        else:
            a,b,c = vertices
            ab,bc,ca = [tuple((x+y)/2 for x,y in zip(s,t)) for s,t in ((a,b),(b,c),(c,a))]
            pending.extend((t,level+1) for t in ((a,ab,ca),(ab,b,bc),(ca,bc,c),(ab,bc,ca)))
    return worst


def budgets():
    return ([triple_budget(j) for j in DEGREES],
            [Q(6**6,720)*whole_box_integral(j) for j in DEGREES])


def audit(weights, mesh, budget, old):
    rows = cell_rows(mesh)
    lower = sum(max(Q(0),dot(row,weights)) for row in rows)
    target = dot(budget,weights)
    triangle = triangle_check(weights)
    return {"weights": weights, "prime_value": sum(weights),
            "rough_triple_upper": triangle, "model_budget": target,
            "single_box_lower": max(Q(0),dot(old,weights)), "cell_lower": lower,
            "excess_lower": lower-target, "cells_up_to_permutation":len(rows),
            "six_factor_rejection":lower > target}


def search(height, mesh):
    budget,old = budgets()
    denom = lcm(*(x.denominator for x in budget+old))
    target = [int(x*denom) for x in budget]
    coarse = [int(x*denom) for x in old]
    triples = mesh_triples()
    values = range(-height,height+1)
    survivors = []
    for tail in product(values,repeat=3):
        # K1 vanishes identically on triples, so the first coefficient is free here.
        if any(dot(row[1:],tail) > -7*30**7 for row in triples):
            continue
        for a in range(-height,min(height,3-sum(tail))+1):
            weights = (a,*tail)
            if max(0,dot(coarse,weights)) <= dot(target,weights):
                survivors.append(audit(weights,mesh,budget,old))
    return {"height":height, "coefficient_vectors":len(values)**4,
            "after_necessary_and_single_box_tests":len(survivors),
            "after_cell_test":sum(not x["six_factor_rejection"] for x in survivors),
            "audits":survivors}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mesh",type=int,default=60)
    sub = parser.add_subparsers(dest="mode",required=True)
    sub.add_parser("search").add_argument("--height",type=int,default=10)
    sub.add_parser("check").add_argument("weights",type=Q,nargs=4)
    args = parser.parse_args()
    if args.mesh <= 0 or args.mesh % 60:
        parser.error("--mesh must be a positive multiple of 60")
    if args.mode == "search":
        if args.height < 0:
            parser.error("--height must be nonnegative")
        output = search(args.height,args.mesh)
    else:
        output = audit(args.weights,args.mesh,*budgets())
    print(json.dumps(output,default=str,indent=2))
