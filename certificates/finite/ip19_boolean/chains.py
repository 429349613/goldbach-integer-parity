"""Finite weighted divisibility chains. Exact small optima and prime-prefix tests."""
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt, prod


def rank_weights(ps, caps):
    # Add one truncated geometric coordinate at a time, in a common denominator.
    coeffs = [1]
    for p, cap in zip(ps, caps, strict=True):
        rows = []
        for k in range(len(coeffs)+cap):
            rows.append([p**(cap-i)*coeffs[k-i] if 0 <= k-i < len(coeffs) else 0
                         for i in range(cap+1)])
        coeffs = list(map(sum, rows))
        assert all(coeffs[k]**2 >= coeffs[k-1]*coeffs[k+1] for k in range(1, len(coeffs)-1))
        # At adjacent ranks the same uniform quantile adds either 0 or 1
        # to this coordinate, leaving the other coordinates nested.
        for k in range(len(rows)-1):
            for j in range(cap+1):
                lhs = sum(rows[k][:j])*coeffs[k+1]
                mid = sum(rows[k+1][:j+1])*coeffs[k]
                rhs = sum(rows[k][:j+1])*coeffs[k+1]
                assert lhs <= mid <= rhs
    return coeffs


def exhaust(ps, caps):
    den = prod(p**c for p, c in zip(ps, caps, strict=True))
    layers = rank_weights(ps, caps)
    numbers, direct = [], [0]*len(layers)
    for exps in product(*(range(c+1) for c in caps)):
        r = prod(p**e for p, e in zip(ps, exps, strict=True))
        direct[sum(exps)] += den//r
        if r != 1:
            numbers.append(r)
    assert direct == layers and layers[0] == den
    numbers.sort()
    parents = [sum(1 << j for j in range(i) if r % numbers[j] == 0)
               for i, r in enumerate(numbers)]
    # A chain either avoids the largest selected integer or ends there.
    count = 1 << len(numbers)
    height, weight = bytearray(count), [0]*count
    maxima = [0]*len(layers)
    for subset in range(1, count):
        i = subset.bit_length()-1
        rest = subset ^ (1 << i)
        h = max(height[rest], 1+height[rest & parents[i]])
        height[subset] = h
        weight[subset] = weight[rest]+den//numbers[i]
        maxima[h] = max(maxima[h], weight[subset])
    best = sorted(layers[1:], reverse=True)
    assert maxima == [sum(best[:k]) for k in range(len(layers))]
    H = F(layers[1], den)
    if max(caps) == 1:
        collision = sum(F(1, p*p) for p in ps)/2
        for m in range(1, len(layers)):
            bound = sum(H**j/factorial(j) for j in range(1, m+1))
            err = collision*sum(H**j/factorial(j) for j in range(m-1))
            assert 0 <= bound-F(maxima[m], den) <= err
    print(f"p={ps} caps={caps}: {count} families, optima at heights 1,2 = "
          f"{F(maxima[1],den)}, {F(maxima[2],den)}")


def prime_prefixes():
    # Interval sums for H, sum p^-2 and sum p^-3. Powers of denominators
    # are rounded separately to avoid ever forming a large primorial.
    top = 239947
    prime = bytearray([1])*(top+1)
    for p in range(2, isqrt(top)+1):
        if prime[p]:
            prime[p*p::p] = bytes(1+(top-p*p)//p)
    scale = 10**18
    sums, count = [0, 0, 0], 0

    def bounds():
        l, u, v = [F(x, scale) for x in sums]
        L, U, V = [F(x+count, scale) for x in sums]
        e2 = ((l*l-U)/2, (L*L-u)/2)
        h2 = ((l*l+u)/2, (L*L+U)/2)
        e3 = ((l**3-3*L*U+2*v)/6, (L**3-3*l*u+2*V)/6)
        return ((h2[0]-L, h2[1]-l), (e2[0]-L, e2[1]-l),
                (e3[0]-L, e3[1]-l),
                (e2[0]+e3[0]-L-L*L/2, e2[1]+e3[1]-l-l*l/2))

    changes = {71: 0, 1049: 1, 82267: 2, 239947: 3}
    for p in range(2, top+1):
        if not prime[p]:
            continue
        if p in changes:
            assert bounds()[changes[p]][1] < 0
        count += 1
        for i in range(3):
            sums[i] += scale//p**(i+1)
        if p in changes:
            j = changes[p]
            lo, hi = bounds()[j]
            assert lo > 0
            print(f"p<={p}: test {j}, gap in billionths "
                  f"[{lo*10**9//1}, {-((-hi*10**9)//1)}]")
        if p == 71:
            assert sums[0]+count < 2*scale
        if p == 277:
            assert sums[0] > 2*scale and bounds()[1][1] < 0


def check():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    exhaust((2, 3, 5, 7), (1, 1, 1, 1))
    exhaust((2, 3, 5), (2, 2, 1))
    exhaust((2, 3), (3, 3))
    # A false extension of the squarefree B_2 estimate to repetitions.
    assert F(1, 2)+F(1, 4) == F(3, 4) > F(1, 2)+F(1, 2)**2/2
    prime_prefixes()


if __name__ == "__main__":
    check()
