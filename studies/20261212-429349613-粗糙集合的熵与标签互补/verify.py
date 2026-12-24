"""Verify rough layers, entropy comparisons and the stored swap witnesses."""
from collections import defaultdict
from math import fsum, isclose, log, log2
from pathlib import Path
from random import Random
import json

def entropy(probs):
    return -fsum(x * log2(x) for x in probs if x > 0)

def mi(cells):
    mass = fsum(cells)
    a,b,c,d = [x / mass for x in cells]
    return entropy([a+b,c+d]) + entropy([a+c,b+d]) - entropy([a,b,c,d])

def check(a,b):
    assert isclose(a,b,abs_tol=1e-10,rel_tol=1e-10), (a,b)

def trial(case):
    N = case['N']
    spf = list(range(N+1))
    omega = [0] * (N+1)
    lam = [0.] * (N+1)
    primes = set()
    for i in range(2,N+1):
        p = spf[i]
        if p == i:
            primes.add(i)
            for j in range(i*i,N+1,i):
                if spf[j] == j:
                    spf[j] = p
            power = p
            while power <= N:
                lam[power] = log(p)
                power *= p
        omega[i] = 1 + omega[i//p]
    even = {i for i in range(2,N-1) if omega[i]%2 == 0}
    rough = {k:{i for i in range(2,N-1) if spf[i]**k > N} for k in (3,4,5)}
    base = {p for p in primes if p < N-1 and (2*p < N or N-p not in primes)}
    plus,minus = map(set,zip(*case['upper_swaps']))
    restored = (base-minus) | plus
    assert len(restored) == len(base) == case['upper_control_size']
    assert not any(N-p in base for p in base)
    assert sum(N-p in restored for p in restored) == case['restored_ordered_pairs']
    groups = defaultdict(list)
    for i in sorted(rough[5]):
        groups[(i%6, *(i in r for r in rough.values()))].append(i)
    rng = Random(case['seed'])
    random_control = set()
    for group in groups.values():
        random_control.update(rng.sample(group,len(primes.intersection(group))))
    models = dict(prime_MI=primes, sharp_MI=even, matched_random_MI=random_control,
                  zero_upper_MI=base, restored_MI=restored)
    weights = {'uniform':[1]*(N+1), 'Lambda':lam, 'Lambda/n':[x/max(1,i) for i,x in enumerate(lam)]}
    checks = 0
    for k,r in rough.items():
        layer = case['layers'][str(k)]
        assert len(r) == layer['size']
        assert len(primes & r) == layer['nprime'] == len(random_control & r)
        defect = {i for i in r if (i in primes) == (i in even)}
        assert defect == {i for i in r if omega[i] == 3}
        assert len(defect) == layer['triprime_defects']
        if k == 3: assert not defect
        for col,key in [('Lambda','prime_power_mass_ratio'), ('Lambda/n','log_prime_power_mass_ratio')]:
            w = weights[col]
            eta = fsum(w[i] for i in r-primes) / fsum(w[i] for i in r)
            check(eta,layer[key])
            if col == 'Lambda':check(entropy([eta,1-eta]),layer['weighted_prime_entropy'])
        p0 = min(primes & r)
        assert set(layer['stats']) == {'reflect','+2','+6','+30','x2','x3','x5',f'x{p0}'}
        for tag,row in layer['stats'].items():
            pairs = []
            for i in sorted(r):
                if tag == 'reflect': j=N-i
                elif tag.startswith('+'): j=i+int(tag[1:])
                else: j=i*int(tag[1:])
                if j in r: pairs.append((i,j))
            assert len(pairs) == row['pairs']
            if tag in ('x2','x3','x5'): assert not pairs
            if not pairs: continue
            for label,w in weights.items():
                ref = row[label]
                mass = fsum(w[i] for i,_ in pairs)
                err = fsum(w[i] for i,j in pairs if i in defect or j in defect) / mass
                check(err,ref['defect_mass'])
                tables = {}
                for name,s in models.items():
                    cells = [0.]*4
                    for i,j in pairs:
                        cells[2*(i in s)+(j in s)] += w[i]
                    check(mi(cells),ref[name])
                    tables[name] = cells
                for a,b in zip(tables['prime_MI'],ref['prime_cells']): check(a,b)
                tv = sum(abs(a-b) for a,b in zip(tables['prime_MI'],tables['sharp_MI'][::-1]))/(2*mass)
                assert tv <= err + 1e-10
                checks += 1
    print(f"N={N}: 3 layers, {checks} weighted comparisons verified")

if __name__ == '__main__':
    cases = json.loads(Path(__file__).with_name('results.json').read_text(encoding='utf8'))
    assert [c['N'] for c in cases] == [10004,100004,100002]
    for case in cases: trial(case)
