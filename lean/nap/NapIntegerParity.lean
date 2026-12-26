import NapIntegerParity.ZZExhaustionAndParityLoc
import NapIntegerParity.U4BeurlingAndDeskObstructions
import NapIntegerParity.SV68GL2AndAngularBounds
import NapIntegerParity.NonHarmonicObstructionsAndChenMilestone
import NapIntegerParity.Sprint2RigidityAndObstructions
import NapIntegerParity.Sprint2Sp33AndSieveBounds
import NapIntegerParity.Sprint3FrontierAndSharpWalls
import NapIntegerParity.Sprint3DistributionAndRegime2
import NapIntegerParity.Sprint3QuadrilinearAndBuchstabSelberg
import NapIntegerParity.Sprint3BHKMAndGRHSqueeze
import NapIntegerParity.Sprint3MultiBetaSP33AndMaster14Adv

/-!
# NapIntegerParity Root Module (Author: nap)

Standalone Lean 4.36.0 machine formalization of verified theorems from
companion studies on integer parity localization, `SP-33`
exhaustion and unconditional `3/7` breakthrough (`W_HDI4` + Complement-Greedy),
Super-Universal Reciprocity, `U4BeurlingCapacityObstruction`, `B22` `U = 5`
4-cycle witness and complementary-arc rational deficits, desk parity X-ray
exact identities, `SV-66`/`SV-68`/`IP-25`/`IP-25+` parity locks and pigeonhole
domination, unified `(θ, α)` Boolean–GRH rigidity and circularity metatheorem,
multiplicative-Sidon `C_4` non-degeneracy, quadratic-product intersection,
7th Kill Adversary `A_del`, dual-torus totient characterization, `SV-59`
non-multiplicative variational identity, asymmetric `P^-` switching dominance,
`SV-62` parity realization, `S_3` character-ring and mod-3 collapse,
balanced-bilinear AP LP `u`-cancellation bounds, `GL_2` uncertainty
conservation exponents, non-harmonic obstructions (inner dilation, Gowers
`U^2/U^3/U^4` parity blindness, universal `p`-adic carry Markov chain),
WZS Lemma 5.1, 6-mark Buchstab telescoping, the conditional `D_{1,2} > 2 H_N`
and `b_cert` rational threshold bridge, the `W_HDI4_AFE_dual` window and
`37/49280` sliver / `GL_3`–`GL_4` Voronoi walls, post-RH/GRH mod-`N` Parseval
and `Δ = 1/4` Nyquist obstructions, `H_D^perp` Fourier, shifted-composite
bilinear, and `IP-30`/`IP-31` sharpenings, Sparse-Voronoi `8527/14080` /
`5/8` / `167/270` / `11/18` distribution and Level-`r'` oldform reduction
theorems with rational Chen comparisons, `B22Separated` Smooth Regime II
elementary `1/24` `q`-van der Corput dominance and Ceiling Theorems C1–C4,
CFZ 2-swap prime-power algebraic telescoping, sharp variational `L^∞` /
Boolean sub-prime density cliffs in `H_{N^θ}^perp`, `B22Separated` elementary
`1/12` fixed-`h` and `1/6` `h`-summed C1-saturating records with 5-variable
Ceilings C5-A/C5-B, dark-matter `H_D^perp` Pythagorean mirror involution,
`Γ_0(2)` Hurwitz–Kronecker closed forms, and Zero-Diagonal Matrix Trace Laws,
and the sign-changing Buchstab–Selberg sieve Universal Additive Decomposition,
certified GRH Selberg-breaking bounds, one-sided-to-two-sided transfer theorem,
Multiplicative Liouville–Sieve Kernel locks, the BHKM 2020 6th-moment × DI82
Theorem 6 `8/13` distribution breakthrough (`391/632`, `233/384`, repaired
`v_NEW2_rev`, pure Selberg cancellation & ceilings), conditional `8/13` Chen /
`2K` / `D_{1,2} > 2.2305 H_N` / historic `1.00 U` central milestone, and the
proved-GRH (`θ = 1/2`) two-sided variational squeeze (`8/5`, `Poly4 < 1.582009`,
2-prime `Z_0`-annihilation `> 7`, and Liouville–Rough hybrid), and the
even-integer Multi-`β` 5-term Hölder distribution breakthrough (`18595/29984`,
`19301/31111`, upgraded Tier 4 `5/8` for all arbitrary `|a| ≤ x^{8/21}`),
conditional Twin-Prime Chen (`5/8` + BFI `4/7`) milestones (`2K < 6.5`,
`D_{1,2}^{twin} > 2.4151`, `1 + 1.689559`, `T + C_{1/6}^{twin} > 1.0485 U_2`),
unconditional zero-KS level-averaged BHKM6 `SP-33` record (`431/31668`,
remaining sliver `40/87087`, repaired oldform/small-`V`/non-coprime `g^{-2}`),
anti-template structural obstructions (non-commuting mod-`(N ± 1)` involutions,
odd-`(N + 1)` polynomial identity, real-quadratic & Titchmarsh `3×` odd-`N`
reversals), universal non-ansatz prime-subset lower bound (`δ ≥ ρ θ / 4`),
universal composite-swapping immunity, and kernel-`decide` verification of the
Master `14 × 14` and Split-`14 × 17` Minimal Killing-Set Theorem.

The Chen comparisons use the literal rational endpoints in their statements.
For the revised outward bounds, see `IntegerParity.Sieve.SV70Rounding` in the
separate main package. The comparisons here do not certify the sieve inputs
or establish a continuous optimum from a finite grid.
-/
