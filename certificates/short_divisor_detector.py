"""Discover a rough triple-factor detector and verify it using rational arithmetic.

discover uses SciPy for proposals; verify uses the Python standard library.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path

from rough_weight_search import DEGREES, bernstein_range, dot, ordered_parts, triple_budget
from six_layer_upper import high_even_upper, positive_mass


TRIANGLE = ((Q(1, 5), Q(1, 5), Q(3, 5)),
            (Q(1, 5), Q(2, 5), Q(2, 5)),
            (Q(1, 3),) * 3)
ERROR = Q(39, 10_000)


def triple_row(point, degrees):
    return [1 - sum((1-2*x)**j for x in point) for j in degrees]


def exact_solution(rows, rhs):
    """Solve a small square system after a numerical search has suggested a basis."""
    work = [list(map(Q, row)) + [Q(b)] for row, b in zip(rows, rhs, strict=True)]
    n = len(work)
    if any(len(row) != n+1 for row in work):
        raise ValueError("the proposed dual support is not square")
    for col in range(n):
        pivot = next((r for r in range(col,n) if work[r][col]), None)
        if pivot is None:
            raise ValueError("singular proposed dual support")
        work[col], work[pivot] = work[pivot], work[col]
        scale = work[col][col]
        work[col] = [x/scale for x in work[col]]
        for i in range(n):
            if i != col:
                work[i] = [a-work[i][col]*b for a,b in zip(work[i],work[col])]
    return [row[-1] for row in work]


def discover(grid=600):
    import numpy as np
    from scipy.optimize import linprog

    if grid < 15 or grid % 15:
        raise ValueError("grid must be a multiple of 15")
    points = list(ordered_parts(grid,3,grid//5,grid))
    coordinates = np.array(points, dtype=float)/grid
    bases = {}
    for top in (5,7):
        degrees = tuple(j for j in DEGREES if 1 < j <= top)
        matrix = np.column_stack([1-((1-2*coordinates)**j).sum(axis=1) for j in degrees])
        count = len(points)
        constraints = np.block([[-matrix, np.zeros((count,1))], [matrix,-np.ones((count,1))]])
        fit = linprog([0]*len(degrees)+[1], A_ub=constraints, b_ub=[-1]*count+[1]*count,
                      bounds=(None,None), method="highs")
        if not fit.success:
            raise ValueError(fit.message)
        proposed = np.flatnonzero(fit.ineqlin.marginals < -1e-7)
        nodes = []
        columns = []
        for index in proposed:
            point = [Q(x,grid) for x in points[index % count]]
            lower = index < count
            row = triple_row(point,degrees)
            columns.append([x if lower else -x for x in row]+[int(not lower)])
            nodes.append({"point":list(map(str,point)), "side":"lower" if lower else "upper"})
        masses = exact_solution(zip(*columns), [0]*len(degrees)+[1])
        for node,mass in zip(nodes,masses):
            node["mass"] = str(mass)
        bases[str(top)] = nodes
        if top == 7:
            rounded = [Q(round(float(x)*10_000),10_000) for x in fit.x[:-1]]
            weights = [-sum(rounded), *rounded]
    return {"degrees":list(DEGREES), "weights":list(map(str,weights)),
            "claimed_error":str(ERROR), "dual_lower_bounds":bases}


def error_floor(top, witness):
    degrees = tuple(j for j in DEGREES if 1 < j <= top)
    residual = [Q(0)] * len(degrees)
    sums = {"lower":Q(0), "upper":Q(0)}
    for node in witness:
        point = list(map(Q,node["point"]))
        side, mass = node["side"], Q(node["mass"])
        if len(point) != 3 or sum(point) != 1 or min(point) < Q(1,5):
            raise ValueError("dual node outside the rough triangle")
        if side not in sums or mass < 0:
            raise ValueError("invalid dual multiplier")
        sums[side] += mass
        signed = mass if side == "lower" else -mass
        residual = [r+signed*x for r,x in zip(residual,triple_row(point,degrees))]
    if any(residual) or sums["upper"] != 1:
        raise ValueError("dual identity did not verify")
    return sums["lower"]-1


def certify_triangle(weights, error, max_depth=8):
    pending = [(TRIANGLE,0)]
    leaves = 0
    while pending:
        triangle,depth = pending.pop()
        low,high = bernstein_range(weights,triangle)
        if low >= 1 and high <= 1+error:
            leaves += 1
            continue
        for vertex in triangle:
            value = dot(weights,triple_row(vertex,DEGREES))
            if not 1 <= value <= 1+error:
                raise ValueError(f"triangle bound violated at {vertex}")
        if depth == max_depth:
            raise ValueError("triangle subdivision inconclusive at the depth limit")
        a,b,c = triangle
        ab,bc,ca = [tuple((p+q)/2 for p,q in zip(s,t)) for s,t in ((a,b),(b,c),(c,a))]
        pending.extend((tri,depth+1) for tri in ((a,ab,ca),(ab,b,bc),(ca,bc,c),(ab,bc,ca)))
    return leaves


def certify_scalar_remainder(weights):
    """Prove |P(z)+z| <= 1/100 on [0,3/5] for the two even layers."""
    coefficients = dict(zip(DEGREES,weights))
    coefficients[1] += 1
    degree = max(DEGREES)
    for cell in range(12):
        a,b = Q(cell,20),Q(cell+1,20)
        for i in range(degree+1):
            control = Q(0)
            for j,w in coefficients.items():
                value = sum(comb(i,h)*comb(degree-i,j-h)*b**h*a**(j-h)
                            for h in range(max(0,j+i-degree),min(i,j)+1))
                control += w*value/comb(degree,j)
            if abs(control) > Q(1,100):
                raise ValueError("scalar remainder certificate failed")
            # For z>=0, P(z)<=0 gives Q(pq)>=0, including exact equality at z=0.
            linear_z = ((degree-i)*a+i*b)/degree
            if control-linear_z > 0:
                raise ValueError("semiprime nonnegativity certificate failed")


def even_semiprime_interval(sieve_weights, terms=24):
    """Sorted rough two-factor integral, substituting z=1-2*min(a,b)."""
    z = Q(3,5)
    polynomial = [(0,sum(sieve_weights)), *((j,-w) for j,w in zip(DEGREES,sieve_weights))]
    partial = 2*sum(w*z**(2*k+j+1)/(2*k+j+1)
                    for k in range(terms) for j,w in polynomial)
    sup = sum(abs(w)*z**j for j,w in polynomial)
    error = 2*sup*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return partial-error,partial+error


def full_layer_audit(weights):
    f = (3-7*weights[0], *[-7*w for w in weights[1:]])
    if f != tuple(Q(v,5000) for v in (50413,-7784,44688,-72317)):
        raise ValueError("the separate two- and four-layer Lean sign certificate is for a different weight")
    lo = Q(1,20)
    weak_triangle = ((lo,lo,1-2*lo),(lo,(1-lo)/2,(1-lo)/2),(Q(1,3),)*3)
    triple_low,_ = bernstein_range(weights,weak_triangle)
    if triple_low < 0 or f[3] >= 0 or f[2]+Q(7,5)*f[3] > 0:
        raise ValueError("odd-layer signs did not verify")
    budget = dot(f,[triple_budget(j) for j in DEGREES])
    remaining = budget
    layers = {}
    for n, mesh in ((6,100),(8,60),(10,60)):
        lower,upper,count = positive_mass(f,mesh=mesh,cap=Q(1),n=n)
        layers[n] = {"mesh":mesh, "cells":count, "lower":str(lower), "upper":str(upper)}
        remaining -= upper
    higher = high_even_upper(f)
    remaining -= sum(higher.values())
    two_low,two_high = even_semiprime_interval(f)
    if remaining <= Q(147,10000) or two_high >= -Q(3127,10000):
        raise ValueError("endpoint margins did not verify")
    return {"minimum_exponent":str(lo), "odd_budget":str(budget), "middle_even_layers":layers,
            "high_even_upper":{n:str(x) for n,x in higher.items()},
            "odd_margin_lower":str(remaining), "even_semiprime_interval":list(map(str,(two_low,two_high))),
            "even_endpoint_upper":str(two_high), "two_four_sign_proof":"SeventhMomentDetector.lean"}


def verify(data, *, with_layers=True, full=False):
    if data["degrees"] != list(DEGREES):
        raise ValueError("unexpected kernel basis")
    weights = list(map(Q,data["weights"]))
    error = Q(data["claimed_error"])
    if len(weights) != len(DEGREES) or sum(weights) or not 0 <= error <= ERROR:
        raise ValueError("invalid prime normalization or requested error")
    leaves = certify_triangle(weights,error)
    certify_scalar_remainder(weights)
    floors = {k:error_floor(int(k), data["dual_lower_bounds"][k]) for k in ("5","7")}
    if not (floors["5"] > Q(37,1000) and Q(387,100000) < floors["7"] <= error):
        raise ValueError("claimed comparison of degrees did not verify")
    report = {"triangle_leaves":leaves, "certified_error":str(error),
              "degree_5_error_floor":str(floors["5"]), "degree_7_error_floor":str(floors["7"])}
    if full:
        report["endpoint_audit"] = full_layer_audit(weights)
    elif with_layers:
        sieve_weights = [3-7*weights[0], *[-7*w for w in weights[1:]]]
        budget = dot(sieve_weights,[triple_budget(j) for j in DEGREES])
        low,high,n = positive_mass(sieve_weights,cap=Q(1))
        if high >= budget:
            raise ValueError("six-layer upper bound did not clear the budget")
        report["six_layer"] = {"weights":list(map(str,sieve_weights)),
                               "min_exponent":"1/20", "ordered_cells":n,
                               "mass_lower":str(low), "mass_upper":str(high),
                               "model_budget":str(budget), "margin_lower":str(budget-high)}
        bounds = high_even_upper(sieve_weights)
        margin = budget-high-sum(bounds.values())
        if margin <= 0:
            raise ValueError("the high even layers exceed the remaining budget")
        report["higher_even_upper"] = {n:str(x) for n,x in bounds.items()}
        report["budget_left_for_layers_8_and_10_at_least"] = str(margin)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command",required=True)
    find = sub.add_parser("discover")
    find.add_argument("--grid",type=int,default=600)
    find.add_argument("--out",type=Path)
    replay = sub.add_parser("verify")
    replay.add_argument("certificate",type=Path)
    replay.add_argument("--full",action="store_true",help="recompute the complete odd-model margin and the even endpoint")
    args = parser.parse_args()
    if args.command == "discover":
        data = discover(args.grid)
        verify(data)
        encoded = json.dumps(data,indent=2)+"\n"
        if args.out:
            args.out.write_text(encoded,encoding="utf8")
        else:
            print(encoded,end="")
    else:
        print(json.dumps(verify(json.loads(args.certificate.read_text(encoding="utf8")),full=args.full),indent=2))
