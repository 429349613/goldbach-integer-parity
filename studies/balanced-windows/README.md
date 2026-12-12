# Balanced windows, the prime pair envelope, and isolated holes

**Scope.** The shrinking Bohr set violates a prime pair upper bound even though every polynomial-length window passes a first-order counting test. A different, explicitly defined subset of the primes passes both tests while erasing infinitely many prescribed targets. This comparison uses published inputs on short intervals.

## 1. Every target window has substantial balanced mass

Let N,H be integers, N large, N^(1/20+ε) ≤ H ≤ N/10, for fixed ε>0. Set I=(N,N+H], J=[N/4,N/3], L=log N, U=N/L². For an integer set A write
r_A(m)=#{p in A∩J : m-p in A}, freezing J at this N. For all counted pairs m-p lies in [2N/3,17N/20], so neither summand can be small. In particular for A=P all sums are even and each pair is counted once. We show

    ∑_{m∈I} r_P(m) ≫ε H U;  #{even m∈I : r_P(m) ≥ cε U} ≫ε H.       (1)

**Linear input, precise exceptional set.** [Chaohua Jia, Acta Arith. 76 (1996), theorem p. 21](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf): put θ=1/20+ε₀ for sufficiently small fixed ε₀>0. Apart from O_B(X/log^B X) integer starts y in (X,2X), the forward interval of length y^θ has ≥0.005 y^θ/log y primes, for sufficiently large fixed B. No hypothesis, no exceptional sets of real starts to discretize. We use only ε₀<ε. For a common range y∈[2N/3,17N/20], use e.g. X=N/2. Bare o(N) exceptional points or a single prime in each good interval is insufficient for this argument.

**Mirror and tiling.** Set h=ceil(N^θ) and take floor(H/h) disjoint subwindows (M,M+h] of I. For each prime p∈J, y=M-p is an integer in the above range; distinct p give distinct starts. The number of exceptional p for this M is O_B(N/L^B), whereas the long-interval PNT gives |P∩J|~N/(12L). For each remaining p there are ≫h/L genuine primes q in (y,y+y^θ)⊂(y,y+h]. Thus this subwindow contributes ≫hU. The loss of one incomplete subwindow is harmless since H/h→∞. The same prime p can be reused in different subwindows, but the ordered pairs cannot repeat across them. This proves the first inequality uniformly. More generally the identical implication works at any comparable subwindow scale with ≫h/log N primes except at o(N/log N) starts.

## 2. The pointwise upper envelope and its interval second moment

Omit the absolute twin-prime constant; write s(m)=∏_{ℓ|m, ℓ>2 prime}(ℓ−1)/(ℓ−2) for even m. More locally, for any integer even m and any interval J' of length t≥3,
the number of prime pairs u,m-u with u∈J' is ≪ s(m)t/log²(2t) (an absolute constant). The estimate is independent of the position of J' and of m. In particular r_P(m)≪s(m)U. A proof is worth giving because this extra information is the discriminator.

For each prime ℓ the forbidden classes of u (0,m mod ℓ) have count ρ(ℓ)=1 if ℓ|m, and 2 otherwise. Extend ρ multiplicatively on squarefree numbers. The exact count on any d is tρ(d)/d+O(ρ(d)) by the Chinese remainder theorem. Put D=t^(1/10), z=D^(1/10); use the Selberg upper quadratic form on divisors ≤D of ∏_{ℓ≤z}ℓ, with g(ℓ)=ρ(ℓ)/(ℓ−ρ(ℓ)), g squarefree multiplicative, and G(D)=∑_{d≤D}g(d) on this support. For completeness the minimizing weights are λ_d=μ(d)∏_{ℓ|d}(1+g(ℓ)) G_d(D/d)/G(D), where G_d excludes factors of d. They satisfy |λ_d|≤1 because all products ab with a|d, (b,d)=1, b≤D/d occur in G(D). The main quadratic form equals 1/G(D): writing f(d)=ρ(d)/d, use f([d,e])=f(d)f(e)∑_{k|(d,e)}1/g(k) and divisor inversion. More explicitly, if Y_k=∑_{k|d}λ_d f(d), then λ_1=∑μ(k)Y_k=1, the quadratic form is ∑Y_k²/g(k), and the equality minimizer Y_k=μ(k)g(k)/G(D) gives exactly the displayed weights. The upper bound on survivors is therefore t/G(D)+O(D⁴), since ∑_{d,e≤D}ρ([d,e])≤D⁴.

Normalize the unrestricted weights g(d) to a probability measure; divisibility by each ℓ≤z has probability ρ(ℓ)/ℓ independently. The expected log d is ≤2∑_{ℓ≤z}log ℓ/ℓ ≤3 log z for z large (Mertens), so at least 7/10 of the mass lies at d≤D. Thus 1/G(D)≪∏_{ℓ≤z}(1−ρ(ℓ)/ℓ)≪s(m)/log² z: compare odd factors 1−2/ℓ to (1−1/ℓ)², multiplying by (ℓ−1)/(ℓ−2) when ℓ|m. Handle prime summands ≤z separately by ≤2z candidates. Both O(t^0.4) and O(z) are absorbed, proving the local envelope. Compare [R. C. Vaughan, Selberg sieve notes, Example 5](https://personal.science.psu.edu/rcv4/571s25/Class571-04.pdf).

For odd primes set a(ℓ)=((ℓ−1)/(ℓ−2))²−1=2/ℓ+O(1/ℓ²)>0, with a(3)=3. Use the squarefree multiplicative extension supported on odd integers. For even m, s(m)²=∑_{d|m}a(d). Counting multiples gives, uniformly,

    ∑_{even m∈I}s(m)² ≤ H∏ℓ(1+a(ℓ)/ℓ)+∏_{ℓ≤2N}(1+a(ℓ)) ≪ H+log²N.

The first product converges and the second bound follows from the displayed first-order coefficient and Mertens. Hence ∑r_P²≪U²H in our range. Remove the m with r_P(m)<cU, taking c small enough to retain at least half the mass in (1). By Cauchy–Schwarz the remaining support has ≫H points, giving (1). No estimate here makes the exceptional density tend to zero, much less rules out a specified exception.

## 3. Why the shrinking Bohr set exceeds this envelope

Use exactly the set S from [the shrinking Bohr construction, §2](../bohr-set/README.md). The following statements about S are deductions from its construction, **not** claims about all BV sets. Fix any α>0. On any interval of length t≥N^α with all positions comparable to N and t≤N, we have

    # S∩interval = ∫interval du/log u + O_{α,A}(t/log^A N)     (any fixed A>0).

Indeed use the Bohr truncations segment by segment, q=1. There are J₀=N^o(1) intersected segments across O(1) dyadic blocks and the sieve divisors are bounded by D₀=N^o(1). With Fourier truncation K=floor(t^(1/3)), the summed endpoint and discrepancy errors are ≪J₀D₀+t log(2D₀)/K+J₀KD₀², negligible compared with t/log^A N. To see the last term directly, sum 1/(k‖k√2 d‖)≪d over k≤K for each d≤D₀, by ‖a√2‖≫1/a. Each segment's sieve tail and density fit errors multiply its *actual intersected length* and sum to ≪_A t/log^A N, as in Bohr §2. Thus for every target window N^α≤H≤N/10 the same direct pair count gives ∑r_S(m)≫HU, without any exceptional-start argument.

But every balanced summand has phase {√2 u}<δ with δ=C(log log N)²/log N (choose a large absolute C), by the defining segment density of the Bohr set. Consequently positive r_S(m) requires {√2 m}<2δ. Erdős–Turán with cutoff √H and ‖k√2‖≫1/k bounds the support by O(Hδ+√H)=O(Hδ). Some occupied even m therefore has r_S(m)≫U/δ. The uniform elementary bound s(m)≪log log N follows by splitting factors at log N, using Mertens below the split and ∑_{ℓ|m,ℓ>log N}1/ℓ≪1 above. In particular in **each** such interval

    max_{even m∈I} r_S(m)/(s(m) U) ≫ log N/(log log N)^3 →∞.

This is a sign-sensitive distinction: the too-large *positive* counts forced on the surviving sums, not a supposition that the missing sums violate an upper bound. No lower bound on a named target follows by excluding this model.

## 4. A different fixed countermodel survives BOTH tests

Let T_j=2^(2^j), j≥2. Start from P and for each T_j delete the larger endpoint of every actual prime pair summing to T_j (both endpoints coincide only on a diagonal, where deleting one suffices). Equivalently delete those p≥T_j/2 with T_j−p prime; call the fixed remainder A. Each deletion lies in [T_j/2,T_j]. A is computable and contains **zero** representations of each T_j, balanced or not. One can decide membership of a prime p by checking only the targets in [p,2p].

On [X,2X] for large X at most one such strip intersects, by T_{j+1}=T_j². If an interval (x,x+h] with x comparable to X, h≤X, crosses an endpoint, it still meets at most one strip for sufficiently large X (the relevant dyadic dilate has fixed ratio). The local upper sieve of §2 applied to the entire interval, m=T_j, gives **at most** O(h/log²(2h)) deleted primes, since s(T_j)=1. This handles small complementary primes, including 2, with the ≤2z term. Thus for every fixed δ>0 and X^δ≤h≤X the difference between prime and model counts there is Oδ(h/log²X)=o(h/log X). A inherits Jia's quantitative lower counts on the same good starts, the long-interval PNT, the positive window conclusion (same tiling proof), and **all** the true upper bounds in §2 because A⊂P. Yet infinitely many assigned targets are missing. This is a certificate of failure of this pair of tests, not a counterexample to Goldbach and not a claim that A preserves all-log relative BV, exact PNT errors, or Selberg's functional equation.

**A non-tautological stopping test (open, not an input).** Put u(m)=r_P(m)/s(m) for even m in I with J frozen. The mass bound and ∑s(m)≪H show some m in I has u(m)≫U. An independently established uniform upper estimate on normalized adjacent fluctuations, e.g.

    ∑_{even m,m+2∈I} |u(m+2)−u(m)|² = o(U²/H)                    (F)

at one polynomial comparison scale H=N^(1/20+ε) would, by telescoping and Cauchy–Schwarz, make the oscillation throughout each window o(U), excluding even one hole (choose N just below the target). This is sufficient, much stronger than necessary, and contains no assumed pointwise lower bound. The surviving subset A forces an energy ≥cU²/H in windows meeting a hole and a rich point; averaging lower counts or raising their number of test scales does not prove (F). A target-by-target method would need new arithmetic input, for example genuinely signed estimates for the nearby four-prime correlations obtained when expanding the square in (F), not merely a new pointwise upper sieve. No such estimate is supplied here.

## 5. Prior art, status, reproduction

Previous work on many Goldbach numbers in short intervals includes [N. Watt, Acta Arith. 72 (1995), pp. 132–133](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7223.pdf). The parameter product following Theorem 1 can give shorter windows for unrestricted representations. See also [Pintz’s overview](https://www.numdam.org/item/JTNB_2009__21_2_357_0/). The conditional result of [Chirre–Hagen, Theorem 1](https://link.springer.com/article/10.1007/s40993-026-00767-6) gives existence in an explicit log² window under RH. The present argument uses balanced multiplicities.

The arguments in `1–4 rely on the stated analytic inputs. Run `python -B verify.py` in this directory. The verifier counts balanced pairs in two ways (mirror intervals and fixed sums), checks the singular-factor identity by exact rational arithmetic, tests all prescribed holes in its finite range and verifies the finite fluctuation inequality. The asymptotic constants are outside these finite checks.

Finite receipt: targets 16, 256, 65536 deleted 2, 8, 435 larger prime endpoints respectively. In (65472,65600] the true primes gave 6446 balanced pairs on 64 even targets (minimum 49); the subset gave 5602 on 63 (minimum zero). These counts are deterministic diagnostics only.
