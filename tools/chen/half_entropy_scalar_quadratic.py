"""Three finite Markov witnesses at entropy greater than one half.

Run with py -3.14 -B. Stationarity is exact. Trigonometry, logarithms and
the three-by-three dual solve use outward interval arithmetic.
"""
import sympy as sp
from mpmath import iv


CASES = (
    (0, (886, 5220, 1673, 8343, 929, 7328, 3775, 9032,
         968, 6225, 2673, 9070, 1657, 8326, 4780, 9114)),
    (100, (9082, 64, 1225, 15, 6042, 10, 73, 2814,
           8407, 26, 652, 10, 5431, 4474, 72, 3118)),
    (104, (8927, 54, 1006, 17, 5557, 10, 53, 2836,
           8140, 21, 522, 10, 4971, 4615, 69, 3125)),
)


def rational_interval(q):
    return iv.mpf(int(q.p)) / int(q.q)


def mean_and_entropy(digit_probabilities, precision_bits=27):
    n = len(digit_probabilities)
    probabilities = [sp.Rational(p, 10000) for p in digit_probabilities]
    transition = sp.zeros(n)
    for state, prob in enumerate(probabilities):
        transition[state, 2 * state % n] = 1 - prob
        transition[state, 2 * state % n + 1] = prob
    system = transition.T - sp.eye(n)
    system[n-1, :] = sp.ones(1, n)
    stationary = system.inv() * sp.eye(n)[:, n-1]
    assert stationary.T * transition == stationary.T and sum(stationary) == 1
    probs = [rational_interval(p) for p in probabilities]
    stationary_iv = iv.matrix([[rational_interval(s) for s in stationary]])
    transition_iv = iv.matrix([[rational_interval(transition[i, j])
                                for j in range(n)] for i in range(n)])
    entropy = -sum(s * (p * iv.log(p) + (1 - p) * iv.log(1 - p))
                   for s, p in zip(stationary_iv, probs)) / iv.log(2)
    phase = iv.matrix([1] * n)
    for j in range(precision_bits, 0, -1):
        phase = transition_iv * phase
        root = iv.exp(2 * iv.j * iv.pi / (2**j))
        for state in range(1, n, 2):
            phase[state] *= root
    truncated = (stationary_iv * phase)[0]
    error = 2 * iv.pi / (2**precision_bits) * iv.mpf([-1, 1])
    return iv.mpc(truncated.real + error, truncated.imag + error), entropy


def main():
    iv.dps = 35
    rows = []
    for direction, probability in CASES:
        z, entropy = mean_and_entropy(probability)
        assert entropy > iv.mpf("0.501")
        normal = iv.exp(2 * iv.j * iv.pi * direction / 256)
        rows.append([(normal*z*z).real, (normal*z).real, normal.real])
        print("entropy", entropy, "z", z)
    dual_weights = iv.lu_solve(iv.matrix(rows).T, iv.matrix([1, 1, 1]))
    assert all(w > 0 for w in dual_weights)
    min_ratio = 1 / sum(dual_weights)
    print("dual weights", dual_weights, "guaranteed ratio", min_ratio)
    assert min_ratio > iv.mpf("0.39733")


if __name__ == "__main__":
    main()
