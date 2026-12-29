"""First ordinary cutoff and all smallest forcing sets, C1 always fixed."""
from collections import Counter, defaultdict
from pathlib import Path
import runpy

N1, N2 = 9699690, 9699722


def realize(M, P, classes, degree, small, extra=None):
    """Integer witness. A mass z in a class of c sites uses divmod(z,2)."""
    selected = set(small)
    if extra:
        selected.add(extra)
    sizes = Counter()
    for sig, count in classes.items():
        sizes[tuple(d for d in sig if d in selected)] += count
    weight = Counter()
    if extra:
        pair = tuple(p for p in small if extra % p == 0)
        assert len(pair) == 2 and pair[0]*pair[1] == extra
        weight[pair+(extra,)] = degree[extra]
    for p in small:
        weight[p,] = degree[p]-sum(x for sig, x in weight.items() if p in sig)
    left = M-sum(weight.values())
    weight[()] = min(2*sizes[()], left)
    prime_mass = left-weight[()]
    assert 0 <= prime_mass <= 2*P
    for sig, z in weight.items():
        full, one = divmod(z, 2)
        assert full >= 0 and full+one <= sizes[sig]
    assert sum(weight.values())+prime_mass == M
    for d in selected:
        assert sum(x for sig, x in weight.items() if d in sig) == degree[d]
    if not extra:
        raw = M-sum(degree[p] for p in small)-2*sizes[()]
        assert prime_mass == max(0, raw)
    return prime_mass


def above(size, threshold, initial, labels, degree, hits):
    """Enumerate all size-element sets with raw bound strictly above threshold."""
    found = {}

    def visit(chosen, covered, score, remaining):
        need = size-len(chosen)
        if not need:
            assert score > threshold
            found[tuple(sorted(chosen))] = score
            return
        gains = sorted(((degree[p]-2*(hits[p] & covered).bit_count(), p)
                        for p in remaining), reverse=True)
        # Future gains only decrease. The same bound covers all later siblings.
        for i in range(len(gains)-need+1):
            if score+sum(x for x, _ in gains[i:i+need]) <= threshold:
                break
            gain, p = gains[i]
            visit(chosen+(p,), covered | hits[p], score+gain, [q for _, q in gains[i+1:]])

    visit((), 0, initial, labels)
    return found


def audit(n, P, classes):
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    M = P+sum(classes.values())
    degree, solo, hits, cost = Counter(), Counter(), Counter(), Counter()
    overlap = defaultdict(Counter)
    offset = 0
    for sig, count in classes.items():
        core = [d for d in sig if d < 899]
        assert len(core) <= 4
        for d in sig:
            degree[d] += count
            if d >= 899:
                cost[d] += count*max(1, len(core)-1)
        for p in core:
            for d in sig:
                if d != p:
                    overlap[p][d] += count
        if len(core) == 1:
            solo[core[0]] += count
        if len(core) > 1:
            # Only multi-hit positions can occur in an intersection.
            block = ((1 << count)-1) << offset
            offset += count
            for p in core:
                hits[p] |= block
    labels = sorted(d for d in degree if d < 899)
    assert len(labels) == 145 and len(degree) == 494 and min(cost) == 899
    assert all(p >= 2 and all(p % j for j in range(2, p)) for p in labels)
    assert 623**5 < n*n < 624**5
    margin = min(2*solo[p]-degree[p] for p in labels)
    assert margin == (124 if n == N1 else 15)
    assert sum(sorted(degree.values(), reverse=True)[:13]) < M
    assert sum(degree[p] for p in labels) < M
    early = tuple(labels[:12])
    assert early[-1] == 73 and labels[12] == 79
    expected = (0, 1644, 34868, 41002) if n == N1 else (0, 236, 7768, 9151)
    values = tuple(realize(M, P, classes, degree, [p for p in labels if p <= d])
                   for d in (78, 79, 623, 898))
    assert values == expected
    print(f"N={n}: minimum at 78,79,623,898 = {values}, solo margin={margin}")

    # A set of 13 rows with j >= 1 large rows. Keep all their hits at 1.
    # For a small p bound 2*remaining_singletons - remaining_target from below.
    residual, gain = [], []
    for p in labels:
        small = sorted((z for d, z in overlap[p].items() if d < 899), reverse=True)
        large = sorted((z for d, z in overlap[p].items() if d >= 899), reverse=True)
        for j in range(1, 13):
            residual.append(degree[p]-2*sum(small[:12-j])-sum(large[:j]))
        if p in early:
            gain.append(degree[p]-2*sum(small[:11]))
    assert min(residual) == (118 if n == N1 else 0)
    W, q = max(cost.values()), min(gain)
    assert (W, q) == ((488, 2117) if n == N1 else (137, 493))
    assert W < q
    # S(R) = 2P-M + 2*|union of hits|-sum of degrees.
    initial = 2*P-M
    best = -405 if n == N1 else -215
    assert above(12, min(-W, best-1), initial, labels, degree, hits) == {early: best}
    for j in range(2, 14):
        # Add j-1 missing early small rows to reach twelve, each gains >= q.
        assert best-(j-1)*q+j*W <= 0
    # For j=1 only the best twelve can require a special placement.
    exceptional = sorted(d for d in cost if best+cost[d] > 0)
    assert exceptional == ([899, 1073, 1147] if n == N1 else [])
    for d in exceptional:
        assert not realize(M, P, classes, degree, early, d)
    print(f"  mixed: min slack={min(residual)}, gain>={q}, cost<={W}, exceptions={exceptional}")

    forced = above(13, 0, initial, labels, degree, hits)
    stats = len(forced), min(forced.values()), max(forced.values())
    assert stats == ((588, 2, 1644) if n == N1 else (94, 1, 236))
    assert forced[tuple(labels[:13])] == values[1]
    weakest = min(forced, key=forced.get)
    assert realize(M, P, classes, degree, weakest) == stats[1]
    print(f"  13 rows: count/min/max={stats}, weakest example={weakest}")


if __name__ == "__main__":
    base = runpy.run_path(str(Path(__file__).with_name("check.py")))
    factor = base["table"](N2)
    for n in (N1, N2):
        P, classes, _ = base["window"](n, factor)
        audit(n, P, classes)
