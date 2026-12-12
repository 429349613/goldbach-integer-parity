"""Exact Boolean normal forms for local expression trees (stdlib only).

For each i modulo the masks' common period, reduce the local polynomial
using x*x=x for every weight slot. diagnose returns JSON data, and verify
checks it against the original tree by a separate truth-table evaluation.
The conclusion applies to all binary weights, including off-prime weights.
"""

import json
from collections import defaultdict
from itertools import product
from math import lcm
from operator import index


_OPS = ("add", "sub", "mul")
_WEIGHTS = ("w", "shift", "perm")


def _read(expression):
    if isinstance(expression, str):
        expression = json.loads(expression)
    slots, moduli = set(), set()
    nodes = 0

    def visit(tree):
        nonlocal nodes
        nodes += 1
        if nodes > 9 or not isinstance(tree, (tuple, list)) or not tree:
            raise ValueError("expected a structural expression of at most nine nodes")
        op, *args = tree
        if op in _OPS and len(args) == 2:
            left, dl = visit(args[0])
            right, dr = visit(args[1])
            degree = dl + dr if op == "mul" else max(dl, dr)
            if degree > 3:
                raise ValueError("structural expression exceeds degree three")
            return (op, left, right), degree
        try:
            vals = tuple(index(a) for a in args)
        except TypeError as exc:
            raise ValueError("invalid expression leaf") from exc
        atom = (op, *vals)
        if op == "mod" and len(vals) == 2 and vals[0] in (3, 5, 7, 11) and 0 <= vals[1] < vals[0]:
            moduli.add(vals[0])
        elif op == "const" and len(vals) == 1 and -2 <= vals[0] <= 2:
            pass
        elif (
            atom == ("w",)
            or op == "shift" and len(vals) == 1 and abs(vals[0]) in (1, 2, 3, 5, 7)
            or op == "perm" and len(vals) == 1 and 1 <= vals[0] <= 5
        ):
            slots.add(atom)
            return atom, 1
        else:
            raise ValueError(f"unsupported expression leaf: {atom!r}")
        return atom, 0

    tree, _ = visit(expression)
    return tree, sorted(slots), lcm(*moduli)


def _polynomial(tree, residue, bits):
    """An integer polynomial with bitset monomials. Union is Boolean multiplication."""
    op = tree[0]
    if op in _WEIGHTS:
        return {bits[tree]: 1}
    if op == "const":
        return {0: tree[1]}
    if op == "mod":
        return {0: int(residue % tree[1] == tree[2])}
    left = _polynomial(tree[1], residue, bits)
    right = _polynomial(tree[2], residue, bits)
    out = defaultdict(int)
    if op == "mul":
        for a, x in left.items():
            for b, y in right.items():
                out[a | b] += x*y
    else:
        out.update(left)
        for b, y in right.items():
            out[b] += y if op == "add" else -y
    return {m: c for m, c in out.items() if c}


def _minimal_cycle(values):
    for n in range(1, len(values) + 1):
        if len(values) % n == 0 and all(x == values[i % n] for i, x in enumerate(values)):
            return values[:n]


def _status(terms):
    order = max((len(t["factors"]) for t in terms), default=0)
    if order == 0:
        return "constant", order
    if order > 1:
        return "unknown", order
    if all(not t["factors"] or t["factors"] == [["w"]] for t in terms):
        return "periodic_single_site", order
    return "mapped_linear", order


def diagnose(expression):
    """Prove the displayed residue cycles, or flag unresolved mixed slots.

    A term means cycle[i % len(cycle)] times the product of its listed slots.
    Empty factors give a weight-independent offset. For mapped_linear, summing
    over i is linear in the original weights too, but its coefficients can
    depend on N, the window and the maps. unknown is not a nonlinearity proof
    for a particular N after collisions, boundary effects and summation.
    """
    tree, slots, period = _read(expression)
    bits = {slot: 1 << i for i, slot in enumerate(slots)}
    tables = {}
    for r in range(period):
        for mask, coeff in _polynomial(tree, r, bits).items():
            if coeff:
                if mask not in tables:
                    tables[mask] = [0]*period
                tables[mask][r] = coeff
    terms = [
        {"factors": [list(slot) for slot in slots if mask & bits[slot]],
         "cycle": _minimal_cycle(values)}
        for mask, values in sorted(tables.items())
    ]
    status, order = _status(terms)
    return {"status": status, "boolean_degree": order,
            "period": lcm(*(len(t["cycle"]) for t in terms)), "terms": terms}


def _value(tree, residue, weights):
    op = tree[0]
    if op in _WEIGHTS:
        return weights[tree]
    if op == "const":
        return tree[1]
    if op == "mod":
        return int(residue % tree[1] == tree[2])
    x = _value(tree[1], residue, weights)
    y = _value(tree[2], residue, weights)
    if op == "add":
        return x + y
    return x - y if op == "sub" else x*y


def verify(expression, certificate):
    """Exhaustively verify a JSON certificate, without using symbolic expansion."""
    tree, slots, period = _read(expression)
    try:
        terms = certificate["terms"]
        status, order = _status(terms)
        if (certificate["status"], certificate["boolean_degree"]) != (status, order):
            return False
        seen = set()
        decoded = []
        for term in terms:
            factors = tuple(tuple(a) for a in term["factors"])
            cycle = term["cycle"]
            if (not cycle or period % len(cycle) or any(type(c) is not int for c in cycle)
                    or not any(cycle) or _minimal_cycle(cycle) != cycle
                    or any(a not in slots for a in factors) or factors != tuple(sorted(set(factors)))
                    or factors in seen):
                return False
            seen.add(factors)
            decoded.append((factors, cycle))
        if certificate["period"] != lcm(*(len(cs) for _, cs in decoded)):
            return False
    except (TypeError, KeyError, ValueError):
        return False
    for values in product((0, 1), repeat=len(slots)):
        weights = dict(zip(slots, values))
        active = [cs for factors, cs in decoded if all(weights[a] for a in factors)]
        for r in range(period):
            if _value(tree, r, weights) != sum(cs[r % len(cs)] for cs in active):
                return False
    return True


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="Certify the Boolean reduction of a structural formula.")
    parser.add_argument("tree", help="serialized JSON expression")
    args = parser.parse_args()
    proof = diagnose(args.tree)
    if not verify(args.tree, proof):
        raise ArithmeticError("independent truth-table verification failed")
    print(json.dumps(proof, separators=(",", ":")))
