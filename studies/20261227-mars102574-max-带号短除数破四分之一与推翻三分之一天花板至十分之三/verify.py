#!/usr/bin/env python3
"""
SV-109 (Wave 5 Track N) — Standalone 100% Pure Python 3.12+ Stdlib Exact Verification Script.

Strictly Tier 0 (Elementary, Zero-GL2, Zero-RH/GRH, Zero-PNT).
Zero external dependencies. Must pass under:
    python3 -E -S -B -X utf8 verify.py

Suites verified:
  Suite 1 (Objective N1): Explicit ALL-N >= 5 signed short-divisor operator Z_w shattering BOTH
      SV-102's 1/6 convex-combination wall AND 1/4 zero-truncation wall simultaneously at:
          g_cert = 158/625 = 0.252800 > 1/4 = 0.250000  (buf = 1/1000 on all non-pure-E2 states)
      with exact Fraction infinite-tail induction (L=7, C_fin=7/10, C_inf=2/5, M_inf=7;
      D_m >= 3072*4^m*2^(2^m-1)), exact outward-rounded integer DP, exact Fraction 2-piece
      [1,3] U [3,K_max] Bernstein/de Casteljau certification over ALL 6,481 integer states,
      complete multivariate self-exclusion to infinity (pure-top 65+2 tuples, exact 10^200
      integer-interval proof of ALL 1,145 finite-layer orders t=2..12*r_j up to t=456 for L_0..L_6
      and 1,152 Fin(r=1) x Inf(q=1,v1=1) checks, exact Fraction Parabolic Cauchy Contour with
      rigorous 2.06*C_inf = 103/125 unit-bin to u=200 + term-by-term closed-form block contraction
      <= 0.65 for ALL u >= 201 to infinity + m=0..5 anchor & m>=6 perturbation across ALL u <= 29,
      complete multi-infinite proof for ALL q >= 2 to infinity, and exact shifted-center c=3
      Fraction EGF/Bernstein closure of ALL 5 multivariate SE regimes incl. all 54 active kk != 0),
      pure exact Fraction small-N direct divisor sums (N in {5, 10, 31, 100, 121, 169, 232}),
      exhaustive real-integer direct divisor sums up to N = 100,000, and deterministic
      Proth-certified large-N direct Mobius-lattice tests at N = 2^2400 and N = 2^12000.
  Suite 2 (Objective N2.1): Refutation of the 1/3 asymptotic ceiling:
      limsup g*(N) <= 3/10 < 1/3 (exact symbolic Fraction Farkas identity M=3..40 immune to
      non-squarefree weights + 140-digit Proth witness N* = 4*Pi_37^2 giving g*(N*) <= 123/370 < 1/3
      + pure-Bertrand all-N >= (3*Pi'_37)^2 & M >= 4 H5 checks + exact rational infinite-T Master
      LP sharpness witness F*(t) = 3/10).
  Suite 3 (Objective N2.2): Divisor-norm & l^1 phase transition map:
      ||w||_div <= exp(34*sqrt(log L) + O(log log L)) = L^{o(1)} (NO blow-up across 1/6 or 1/4;
      exact Cauchy-Schwarz constant 25.2114 < conservative 32.9403 < 34) and exact unconditional
      prime-square Mertens lower bounds ||w||_div >= g * sum_{p<sqrt(N)} 1/p,
      ||w||_1 >= g * pi(sqrt(N)-1) verified against actual certified Z_w.
  Suite 4 (Objective N3): Exact spectral, filter & parity-barrier consequences (SV-93 & IP-40):
      Exact Fraction (1+g_cert)/(1-g_cert) = 783/467 > 5/3 = cosh(log 3), fixed-eps O(log(1/eps))
      Chebyshev degrees, exact Goldbach-scale Chebyshev ceil(acosh(e^L)/gamma) / asymmetric
      Butterworth (1/3 -> 1/4) / Gonchar-Zolotarev AGM capacity tables, live SV-93 high-conductor
      matrices B_w = P_+ B_{w,0} P_+ on N in {60, 100, 101, 121, 139, 210, 232, 330} comparing
      Z_Mang, Z_unif, actual certified Z_w, and Z_ideal (proving exact null-kernel invariance &
      persistence of Omega(L^4) inverse-energy wall), plus primorial B_{w,0} and
      w_- = 1 - lambda (x) lambda parity-blindness checks (N = 210, 2310, 30030).
"""
from __future__ import annotations
import math
import sys
import time
from fractions import Fraction

# =============================================================================
# HARDCODED CERTIFIED OPERATOR PARAMETERS (GRAND-269, L=7, C_fin=7/10, C_inf=2/5, M_inf=7)
# =============================================================================
D0 = 24
L_FIN = 7
A_E = Fraction(11, 24)
C_FIN = Fraction(7, 10)
C_INF = Fraction(2, 5)
M_INF = Fraction(7, 1)
TH_INF = Fraction(1, 7)
K0 = Fraction(827, 10)
DV_MAX = 12
G_CERT = Fraction(158, 625)
A_CERT = Fraction(997573, 1000000)
BUF = Fraction(1, 1000)
Q_W = 1000000
B2_IDXS = [3, 4]
B3_IDX = 5

BANDS: list[tuple[str, Fraction, Fraction]] = [
    ('B0', Fraction(1, 24), Fraction(1, 14)),
    ('B1a', Fraction(1, 14), Fraction(1, 9)),
    ('B1b', Fraction(1, 9), Fraction(1, 6)),
    ('B2a', Fraction(1, 6), Fraction(5, 24)),
    ('B2b', Fraction(5, 24), Fraction(1, 4)),
    ('B3', Fraction(1, 4), Fraction(1, 3)),
    ('E1a', Fraction(1, 3), Fraction(3, 8)),
    ('E1b', Fraction(3, 8), Fraction(5, 12)),
    ('E1c', Fraction(5, 12), Fraction(11, 24)),
]
NB = len(BANDS)

MONS: list[tuple[int, ...] | str] = [
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0, 0, 0), (0, 0, 0, 0, 0, 2, 0, 0, 0, 0),
    (0, 0, 0, 0, 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 1, 1, 0, 0, 0, 0), (0, 0, 0, 0, 2, 0, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0, 1, 0, 0, 0), (0, 0, 0, 1, 0, 1, 0, 0, 0, 0),
    (0, 0, 0, 1, 1, 0, 0, 0, 0, 0), (0, 0, 0, 2, 0, 0, 0, 0, 0, 0), (0, 0, 0, 3, 0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0, 1, 0, 0), (0, 0, 1, 0, 0, 0, 1, 0, 0, 0),
    (0, 0, 1, 0, 0, 1, 0, 0, 0, 0), (0, 0, 1, 0, 1, 0, 0, 0, 0, 0), (0, 0, 1, 1, 0, 0, 0, 0, 0, 0), (0, 0, 1, 1, 1, 0, 0, 0, 0, 0), (0, 0, 1, 2, 0, 0, 0, 0, 0, 0), (0, 0, 2, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 2, 0, 0, 1, 0, 0, 0, 0), (0, 0, 2, 0, 1, 0, 0, 0, 0, 0), (0, 0, 2, 1, 0, 0, 0, 0, 0, 0), (0, 0, 3, 0, 0, 0, 0, 0, 0, 0), (0, 0, 3, 1, 0, 0, 0, 0, 0, 0), (0, 0, 4, 0, 0, 0, 0, 0, 0, 0),
    (0, 1, 0, 0, 0, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0, 0, 1, 0), (0, 1, 0, 0, 0, 0, 0, 1, 0, 0), (0, 1, 0, 0, 0, 0, 1, 0, 0, 0), (0, 1, 0, 0, 0, 1, 0, 0, 0, 0), (0, 1, 0, 0, 1, 0, 0, 0, 0, 0),
    (0, 1, 0, 0, 2, 0, 0, 0, 0, 0), (0, 1, 0, 1, 0, 0, 0, 0, 0, 0), (0, 1, 0, 1, 0, 1, 0, 0, 0, 0), (0, 1, 0, 1, 1, 0, 0, 0, 0, 0), (0, 1, 0, 2, 0, 0, 0, 0, 0, 0), (0, 1, 1, 0, 0, 0, 0, 0, 0, 0),
    (0, 1, 1, 0, 0, 1, 0, 0, 0, 0), (0, 1, 1, 0, 1, 0, 0, 0, 0, 0), (0, 1, 1, 1, 0, 0, 0, 0, 0, 0), (0, 1, 2, 0, 0, 0, 0, 0, 0, 0), (0, 1, 2, 1, 0, 0, 0, 0, 0, 0), (0, 1, 3, 0, 0, 0, 0, 0, 0, 0),
    (0, 2, 0, 0, 0, 0, 0, 0, 0, 0), (0, 2, 0, 0, 0, 0, 1, 0, 0, 0), (0, 2, 0, 0, 0, 1, 0, 0, 0, 0), (0, 2, 0, 0, 1, 0, 0, 0, 0, 0), (0, 2, 0, 1, 0, 0, 0, 0, 0, 0), (0, 2, 0, 2, 0, 0, 0, 0, 0, 0),
    (0, 2, 1, 0, 0, 0, 0, 0, 0, 0), (0, 2, 1, 0, 1, 0, 0, 0, 0, 0), (0, 2, 1, 1, 0, 0, 0, 0, 0, 0), (0, 2, 2, 0, 0, 0, 0, 0, 0, 0), (0, 2, 3, 0, 0, 0, 0, 0, 0, 0), (0, 3, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 3, 0, 0, 0, 1, 0, 0, 0, 0), (0, 3, 0, 0, 1, 0, 0, 0, 0, 0), (0, 3, 0, 1, 0, 0, 0, 0, 0, 0), (0, 3, 1, 0, 0, 0, 0, 0, 0, 0), (0, 3, 1, 1, 0, 0, 0, 0, 0, 0), (0, 3, 2, 0, 0, 0, 0, 0, 0, 0),
    (0, 4, 0, 0, 0, 0, 0, 0, 0, 0), (0, 4, 0, 0, 1, 0, 0, 0, 0, 0), (0, 4, 0, 1, 0, 0, 0, 0, 0, 0), (0, 4, 1, 0, 0, 0, 0, 0, 0, 0), (0, 5, 0, 0, 0, 0, 0, 0, 0, 0), (0, 5, 1, 0, 0, 0, 0, 0, 0, 0),
    (0, 6, 0, 0, 0, 0, 0, 0, 0, 0), (0, 7, 0, 0, 0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0, 0, 0, 0, 1), (1, 0, 0, 0, 0, 0, 0, 0, 1, 0), (1, 0, 0, 0, 0, 0, 0, 1, 0, 0),
    (1, 0, 0, 0, 0, 0, 1, 0, 0, 0), (1, 0, 0, 0, 0, 1, 0, 0, 0, 0), (1, 0, 0, 0, 1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 1, 1, 0, 0, 0, 0), (1, 0, 0, 0, 2, 0, 0, 0, 0, 0), (1, 0, 0, 1, 0, 0, 0, 0, 0, 0),
    (1, 0, 0, 1, 0, 1, 0, 0, 0, 0), (1, 0, 0, 1, 1, 0, 0, 0, 0, 0), (1, 0, 0, 2, 0, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0, 1, 0, 0, 0), (1, 0, 1, 0, 0, 1, 0, 0, 0, 0),
    (1, 0, 1, 0, 1, 0, 0, 0, 0, 0), (1, 0, 1, 1, 0, 0, 0, 0, 0, 0), (1, 0, 1, 2, 0, 0, 0, 0, 0, 0), (1, 0, 2, 0, 0, 0, 0, 0, 0, 0), (1, 0, 2, 0, 1, 0, 0, 0, 0, 0), (1, 0, 2, 1, 0, 0, 0, 0, 0, 0),
    (1, 0, 3, 0, 0, 0, 0, 0, 0, 0), (1, 0, 4, 0, 0, 0, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0, 0, 1, 0, 0), (1, 1, 0, 0, 0, 0, 1, 0, 0, 0), (1, 1, 0, 0, 0, 1, 0, 0, 0, 0),
    (1, 1, 0, 0, 1, 0, 0, 0, 0, 0), (1, 1, 0, 1, 0, 0, 0, 0, 0, 0), (1, 1, 0, 1, 1, 0, 0, 0, 0, 0), (1, 1, 0, 2, 0, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 1, 0, 0, 0, 0),
    (1, 1, 1, 0, 1, 0, 0, 0, 0, 0), (1, 1, 1, 1, 0, 0, 0, 0, 0, 0), (1, 1, 2, 0, 0, 0, 0, 0, 0, 0), (1, 1, 3, 0, 0, 0, 0, 0, 0, 0), (1, 2, 0, 0, 0, 0, 0, 0, 0, 0), (1, 2, 0, 0, 0, 1, 0, 0, 0, 0),
    (1, 2, 0, 0, 1, 0, 0, 0, 0, 0), (1, 2, 0, 1, 0, 0, 0, 0, 0, 0), (1, 2, 1, 0, 0, 0, 0, 0, 0, 0), (1, 2, 1, 1, 0, 0, 0, 0, 0, 0), (1, 2, 2, 0, 0, 0, 0, 0, 0, 0), (1, 3, 0, 0, 0, 0, 0, 0, 0, 0),
    (1, 3, 0, 0, 1, 0, 0, 0, 0, 0), (1, 3, 0, 1, 0, 0, 0, 0, 0, 0), (1, 3, 1, 0, 0, 0, 0, 0, 0, 0), (1, 3, 2, 0, 0, 0, 0, 0, 0, 0), (1, 4, 0, 0, 0, 0, 0, 0, 0, 0), (1, 4, 0, 1, 0, 0, 0, 0, 0, 0),
    (1, 4, 1, 0, 0, 0, 0, 0, 0, 0), (1, 5, 0, 0, 0, 0, 0, 0, 0, 0), (1, 6, 0, 0, 0, 0, 0, 0, 0, 0), (2, 0, 0, 0, 0, 0, 0, 0, 0, 0), (2, 0, 0, 0, 0, 0, 0, 0, 1, 0), (2, 0, 0, 0, 0, 0, 0, 1, 0, 0),
    (2, 0, 0, 0, 0, 0, 1, 0, 0, 0), (2, 0, 0, 0, 0, 1, 0, 0, 0, 0), (2, 0, 0, 0, 1, 0, 0, 0, 0, 0), (2, 0, 0, 0, 2, 0, 0, 0, 0, 0), (2, 0, 0, 1, 0, 0, 0, 0, 0, 0), (2, 0, 0, 1, 0, 1, 0, 0, 0, 0),
    (2, 0, 0, 1, 1, 0, 0, 0, 0, 0), (2, 0, 0, 2, 0, 0, 0, 0, 0, 0), (2, 0, 1, 0, 0, 0, 0, 0, 0, 0), (2, 0, 1, 0, 0, 1, 0, 0, 0, 0), (2, 0, 1, 0, 1, 0, 0, 0, 0, 0), (2, 0, 1, 1, 0, 0, 0, 0, 0, 0),
    (2, 0, 2, 0, 0, 0, 0, 0, 0, 0), (2, 0, 2, 1, 0, 0, 0, 0, 0, 0), (2, 0, 3, 0, 0, 0, 0, 0, 0, 0), (2, 1, 0, 0, 0, 0, 0, 0, 0, 0), (2, 1, 0, 0, 0, 0, 1, 0, 0, 0), (2, 1, 0, 0, 0, 1, 0, 0, 0, 0),
    (2, 1, 0, 0, 1, 0, 0, 0, 0, 0), (2, 1, 0, 1, 0, 0, 0, 0, 0, 0), (2, 1, 0, 2, 0, 0, 0, 0, 0, 0), (2, 1, 1, 0, 0, 0, 0, 0, 0, 0), (2, 1, 1, 0, 1, 0, 0, 0, 0, 0), (2, 1, 1, 1, 0, 0, 0, 0, 0, 0),
    (2, 1, 2, 0, 0, 0, 0, 0, 0, 0), (2, 1, 3, 0, 0, 0, 0, 0, 0, 0), (2, 2, 0, 0, 0, 0, 0, 0, 0, 0), (2, 2, 0, 0, 0, 1, 0, 0, 0, 0), (2, 2, 0, 0, 1, 0, 0, 0, 0, 0), (2, 2, 0, 1, 0, 0, 0, 0, 0, 0),
    (2, 2, 1, 0, 0, 0, 0, 0, 0, 0), (2, 2, 2, 0, 0, 0, 0, 0, 0, 0), (2, 3, 0, 0, 0, 0, 0, 0, 0, 0), (2, 3, 0, 1, 0, 0, 0, 0, 0, 0), (2, 3, 1, 0, 0, 0, 0, 0, 0, 0), (2, 4, 0, 0, 0, 0, 0, 0, 0, 0),
    (2, 4, 1, 0, 0, 0, 0, 0, 0, 0), (2, 5, 0, 0, 0, 0, 0, 0, 0, 0), (3, 0, 0, 0, 0, 0, 0, 0, 0, 0), (3, 0, 0, 0, 0, 0, 0, 1, 0, 0), (3, 0, 0, 0, 0, 0, 1, 0, 0, 0), (3, 0, 0, 0, 0, 1, 0, 0, 0, 0),
    (3, 0, 0, 0, 1, 0, 0, 0, 0, 0), (3, 0, 0, 1, 0, 0, 0, 0, 0, 0), (3, 0, 0, 1, 1, 0, 0, 0, 0, 0), (3, 0, 0, 2, 0, 0, 0, 0, 0, 0), (3, 0, 1, 0, 0, 0, 0, 0, 0, 0), (3, 0, 1, 0, 0, 1, 0, 0, 0, 0),
    (3, 0, 1, 0, 1, 0, 0, 0, 0, 0), (3, 0, 1, 1, 0, 0, 0, 0, 0, 0), (3, 0, 2, 0, 0, 0, 0, 0, 0, 0), (3, 0, 3, 0, 0, 0, 0, 0, 0, 0), (3, 1, 0, 0, 0, 0, 0, 0, 0, 0), (3, 1, 0, 0, 0, 1, 0, 0, 0, 0),
    (3, 1, 0, 0, 1, 0, 0, 0, 0, 0), (3, 1, 0, 1, 0, 0, 0, 0, 0, 0), (3, 1, 1, 0, 0, 0, 0, 0, 0, 0), (3, 1, 1, 1, 0, 0, 0, 0, 0, 0), (3, 1, 2, 0, 0, 0, 0, 0, 0, 0), (3, 2, 0, 0, 0, 0, 0, 0, 0, 0),
    (3, 2, 0, 0, 1, 0, 0, 0, 0, 0), (3, 2, 0, 1, 0, 0, 0, 0, 0, 0), (3, 2, 1, 0, 0, 0, 0, 0, 0, 0), (3, 2, 2, 0, 0, 0, 0, 0, 0, 0), (3, 3, 0, 0, 0, 0, 0, 0, 0, 0), (3, 3, 1, 0, 0, 0, 0, 0, 0, 0),
    (3, 4, 0, 0, 0, 0, 0, 0, 0, 0), (3, 5, 0, 0, 0, 0, 0, 0, 0, 0), (4, 0, 0, 0, 0, 0, 0, 0, 0, 0), (4, 0, 0, 0, 0, 0, 1, 0, 0, 0), (4, 0, 0, 0, 0, 1, 0, 0, 0, 0), (4, 0, 0, 0, 1, 0, 0, 0, 0, 0),
    (4, 0, 0, 1, 0, 0, 0, 0, 0, 0), (4, 0, 0, 2, 0, 0, 0, 0, 0, 0), (4, 0, 1, 0, 0, 0, 0, 0, 0, 0), (4, 0, 1, 0, 1, 0, 0, 0, 0, 0), (4, 0, 1, 1, 0, 0, 0, 0, 0, 0), (4, 0, 2, 0, 0, 0, 0, 0, 0, 0),
    (4, 0, 3, 0, 0, 0, 0, 0, 0, 0), (4, 1, 0, 0, 0, 0, 0, 0, 0, 0), (4, 1, 0, 0, 0, 1, 0, 0, 0, 0), (4, 1, 0, 0, 1, 0, 0, 0, 0, 0), (4, 1, 0, 1, 0, 0, 0, 0, 0, 0), (4, 1, 1, 0, 0, 0, 0, 0, 0, 0),
    (4, 1, 2, 0, 0, 0, 0, 0, 0, 0), (4, 2, 0, 0, 0, 0, 0, 0, 0, 0), (4, 2, 0, 1, 0, 0, 0, 0, 0, 0), (4, 2, 1, 0, 0, 0, 0, 0, 0, 0), (4, 3, 0, 0, 0, 0, 0, 0, 0, 0), (4, 3, 1, 0, 0, 0, 0, 0, 0, 0),
    (4, 4, 0, 0, 0, 0, 0, 0, 0, 0), (5, 0, 0, 0, 0, 0, 0, 0, 0, 0), (5, 0, 0, 0, 0, 1, 0, 0, 0, 0), (5, 0, 0, 0, 1, 0, 0, 0, 0, 0), (5, 0, 0, 1, 0, 0, 0, 0, 0, 0), (5, 0, 1, 0, 0, 0, 0, 0, 0, 0),
    (5, 0, 1, 1, 0, 0, 0, 0, 0, 0), (5, 0, 2, 0, 0, 0, 0, 0, 0, 0), (5, 1, 0, 0, 0, 0, 0, 0, 0, 0), (5, 1, 0, 0, 1, 0, 0, 0, 0, 0), (5, 1, 0, 1, 0, 0, 0, 0, 0, 0), (5, 1, 1, 0, 0, 0, 0, 0, 0, 0),
    (5, 2, 0, 0, 0, 0, 0, 0, 0, 0), (5, 2, 1, 0, 0, 0, 0, 0, 0, 0), (5, 3, 0, 0, 0, 0, 0, 0, 0, 0), (5, 4, 0, 0, 0, 0, 0, 0, 0, 0), (6, 0, 0, 0, 0, 0, 0, 0, 0, 0), (6, 0, 0, 0, 0, 1, 0, 0, 0, 0),
    (6, 0, 0, 0, 1, 0, 0, 0, 0, 0), (6, 0, 0, 1, 0, 0, 0, 0, 0, 0), (6, 0, 1, 0, 0, 0, 0, 0, 0, 0), (6, 0, 2, 0, 0, 0, 0, 0, 0, 0), (6, 1, 0, 0, 0, 0, 0, 0, 0, 0), (6, 1, 0, 1, 0, 0, 0, 0, 0, 0),
    (6, 1, 1, 0, 0, 0, 0, 0, 0, 0), (6, 2, 0, 0, 0, 0, 0, 0, 0, 0), (6, 3, 0, 0, 0, 0, 0, 0, 0, 0), (7, 0, 0, 0, 0, 0, 0, 0, 0, 0), (7, 0, 0, 0, 1, 0, 0, 0, 0, 0), (7, 0, 0, 1, 0, 0, 0, 0, 0, 0),
    (7, 0, 1, 0, 0, 0, 0, 0, 0, 0), (7, 1, 0, 0, 0, 0, 0, 0, 0, 0), (7, 1, 1, 0, 0, 0, 0, 0, 0, 0), (7, 2, 0, 0, 0, 0, 0, 0, 0, 0), (8, 0, 0, 0, 0, 0, 0, 0, 0, 0), (8, 0, 0, 1, 0, 0, 0, 0, 0, 0),
    (8, 0, 1, 0, 0, 0, 0, 0, 0, 0), (8, 1, 0, 0, 0, 0, 0, 0, 0, 0), (8, 2, 0, 0, 0, 0, 0, 0, 0, 0), (9, 0, 0, 0, 0, 0, 0, 0, 0, 0), (9, 0, 1, 0, 0, 0, 0, 0, 0, 0), (9, 1, 0, 0, 0, 0, 0, 0, 0, 0),
    (10, 0, 0, 0, 0, 0, 0, 0, 0, 0), (10, 1, 0, 0, 0, 0, 0, 0, 0, 0), (11, 0, 0, 0, 0, 0, 0, 0, 0, 0), (12, 0, 0, 0, 0, 0, 0, 0, 0, 0), 'SHARP_23',
]

W_NUM: list[int] = [
    255017, 255017, 255017, 255017, -389024, -40337, -417255, -190816,
    -68839, -283828, 144745, -485829, -598144, -183876, -14828, -223123,
    269910, 256837, -373803, -145575, 486836, -308051, -210484, -23075,
    -40644, -212317, -379818, -167142, -18620, -13027, -117008, 208099,
    517614, 449949, -172136, 352883, -29928, 2313194, -423973, -760542,
    -466620, -13384603, -513847, -241207, 856375, 4885652, -213049, -741367,
    -283546, -1342, -284198, -632353, -1172167, -14563, 5468777, -245008,
    -1496478, -1709652, 105996, 27767, 39249, 163751, 276303, -713039,
    296678, 29870, -72349, -49124, -149130, -122312, -55091, -8815,
    17497, -19356, -44996, 445156, -340983, 695242, -810641, 3376965,
    -2386336, -329524, 278858, -2557570, 2005248, -2553352, 1606490, 1673933,
    626028, -4526233, 8453211, -15235979, -904264, -2986135, -500323, 2072585,
    1064688, -2027, -12330196, 577739, -638633, 6251360, -3539618, -18372557,
    -1004365, 2455726, -12053386, -543606, 2014805, -17369389, 16570141, 3531627,
    0, 115225, 0, 4475601, -21837999, -703702, -7332743, -25177,
    -140871, 2794301, 12561300, -213167, 1778959, -562594, 246574, -410121,
    -46917, -160907, 325488, -418760, 763821, -3066862, 1755132, -188961,
    1439271, -1187218, 1818684, -1231978, 0, 2739869, -5562334, 12507366,
    1842554, -1174190, -763918, 9897009, 571213, -4735702, 2824026, 14321060,
    -1363594, 13812618, -1624860, 11672759, -15017861, -1500981, 1348982, -129756,
    126935, -6294131, 17438627, 5161560, -1201094, -538202, -8705901, -984413,
    -269539, 280193, 26515, 258295, -429585, 2274995, -1199278, -96244,
    -1015326, 619916, -1669702, -1174646, 3003298, -6745436, -677496, 364909,
    -7756425, 2820353, -2428227, -3684086, -11188383, -5857036, 10349801, -2289739,
    -122505, 3873632, -12298428, -2572797, 2228919, 5157357, 105934, -114404,
    -20205, 223489, -1621172, 840896, -841917, -279861, 2404104, -1168388,
    3343623, 53674, -211905, 7015668, -1247604, 1623470, -1552821, -227159,
    -1816307, 1566554, -1574376, 9010491, -2098885, -2257647, 255631, -101975,
    752428, -715862, 1105758, -2227895, -1387949, 241477, -6840231, -864694,
    3120794, -3303284, 0, -1460265, 1113861, -205495, -27604, -301081,
    365352, -908102, 1485335, -237586, 5575284, -1330708, 2923637, -969965,
    -270300, -34471, -215813, 438351, -712633, -3173606, -1110733, 768980,
    -54192, -241234, 280261, 982927, -274286, 19370, -129413, -17559,
    -56379, -100313, 22576, -20776, -37562,
]

assert len(MONS) == len(W_NUM) == 269
assert G_CERT == Fraction(158, 625) and G_CERT > Fraction(1, 4)


# =============================================================================
# EXACT FRACTION & INTEGER-INTERVAL PRIMITIVES (ZERO FLOATING-POINT TRUST)
# =============================================================================
def cheb_T_poly_exact(max_deg: int, M_val: Fraction) -> list[list[Fraction]]:
    """Exact Fraction power-basis coefficients of phi_m(x) = T_m(1 - 2x/M_val) - 1 (m=1..max_deg)."""
    b = Fraction(-2) / M_val
    T = [[Fraction(1)], [Fraction(1), b]]
    for m in range(2, max_deg + 1):
        p1, p2 = T[m - 1], T[m - 2]
        cur = [Fraction(0)] * (m + 1)
        for j, c in enumerate(p1):
            cur[j] += 2 * c
            cur[j + 1] += 2 * b * c
        for j, c in enumerate(p2):
            cur[j] -= c
        T.append(cur)
    return [[Fraction(1)]] + [[Fraction(0)] + T[m][1:] for m in range(1, max_deg + 1)]


def cheb_eval_exact(deg: int, x: Fraction) -> Fraction:
    if deg == 0:
        return Fraction(1)
    if deg == 1:
        return x
    t0, t1 = Fraction(1), x
    x2 = 2 * x
    for _ in range(2, deg + 1):
        t0, t1 = t1, x2 * t1 - t0
    return t1


def psi_exact_M_and_vals(deg: int, K: int, max_s: int) -> tuple[Fraction, list[Fraction]]:
    """Exact Fraction M_j and [psi(0), ..., psi(max_s)] for Chebyshev profile of degree deg on [1, K]."""
    if deg == 1:
        return Fraction(K), [Fraction(s) for s in range(max_s + 1)]
    x0 = Fraction(K + 1, K - 1)
    t0 = cheb_eval_exact(deg, x0)
    M_exact = (t0 + 1) / (t0 - 1)
    vals = [Fraction(0)]
    for s in range(1, max_s + 1):
        u = Fraction(K + 1 - 2 * s, K - 1)
        tu = cheb_eval_exact(deg, u)
        vals.append((t0 - tu) / (t0 - 1))
    return M_exact, vals


def poly_to_bernstein_exact(c_pow: list[Fraction], a: Fraction, b: Fraction) -> list[Fraction]:
    """Convert power-basis polynomial sum c_pow[k] x^k on [a, b] to exact Bernstein basis on [0, 1]."""
    d = len(c_pow) - 1
    span = b - a
    p = [Fraction(0)] * (d + 1)
    for k, ck in enumerate(c_pow):
        if ck == 0:
            continue
        for j in range(k + 1):
            p[j] += ck * math.comb(k, j) * (a ** (k - j)) * (span ** j)
    bern = []
    for i in range(d + 1):
        val = Fraction(0)
        for j in range(i + 1):
            val += p[j] * Fraction(math.comb(i, j), math.comb(d, j))
        bern.append(val)
    return bern


def bernstein_subdivide_exact(b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    """Exact de Casteljau midpoint subdivision."""
    d = len(b) - 1
    tri = [b[:]]
    for r in range(1, d + 1):
        prev = tri[-1]
        tri.append([(prev[i] + prev[i + 1]) / 2 for i in range(d + 1 - r)])
    left = [tri[r][0] for r in range(d + 1)]
    right = [tri[d - r][r] for r in range(d + 1)]
    return left, right


def bernstein_bisect_cert(b: list[Fraction], lo_req: Fraction, hi_req: Fraction, max_depth: int = 14) -> tuple[bool, Fraction, Fraction]:
    """Exact Fraction Bernstein convex-hull bisection certification on [0, 1]."""
    stack = [(b, 0)]
    w_min, w_max = Fraction(999), Fraction(-999)
    while stack:
        cur, dep = stack.pop()
        bmin, bmax = min(cur), max(cur)
        if bmin >= lo_req and bmax <= hi_req:
            if bmin < w_min:
                w_min = bmin
            if bmax > w_max:
                w_max = bmax
            continue
        if cur[0] < lo_req or cur[-1] < lo_req or cur[0] > hi_req or cur[-1] > hi_req:
            return False, min(cur[0], cur[-1]), max(cur[0], cur[-1])
        if dep >= max_depth:
            return False, bmin, bmax
        L_b, R_b = bernstein_subdivide_exact(cur)
        stack.append((R_b, dep + 1))
        stack.append((L_b, dep + 1))
    return True, w_min, w_max


def bernstein_cert_2piece(q_pow: list[Fraction], K_max: Fraction, lo_req: Fraction, hi_req: Fraction, max_depth: int = 14) -> tuple[bool, Fraction, Fraction]:
    """2-piece [1, 3] U [3, K_max] exact Fraction Bernstein certification."""
    split = Fraction(3)
    if K_max <= split:
        b = poly_to_bernstein_exact(q_pow, Fraction(1), K_max)
        return bernstein_bisect_cert(b, lo_req, hi_req, max_depth=max_depth)
    b1 = poly_to_bernstein_exact(q_pow, Fraction(1), split)
    ok1, mn1, mx1 = bernstein_bisect_cert(b1, lo_req, hi_req, max_depth=max_depth)
    if not ok1:
        return False, mn1, mx1
    b2 = poly_to_bernstein_exact(q_pow, split, K_max)
    ok2, mn2, mx2 = bernstein_bisect_cert(b2, lo_req, hi_req, max_depth=max_depth)
    return (ok1 and ok2), min(mn1, mn2), max(mx1, mx2)


def e23_range_exact(s2: int, s3: int, B_rem: Fraction) -> list[int]:
    """Exact 7-Case Pigeonhole Lemma (Lemma 1.1) for SHARP_23 count e_23."""
    if s2 == 0 or s3 == 0:
        return [0]
    if s2 == 1 and s3 == 1:
        return [1] if B_rem <= Fraction(1, 2) else [0, 1]
    if s2 == 2 and s3 == 1:
        return [2] if B_rem <= Fraction(2, 3) else [0, 1, 2]
    if s2 == 3 and s3 == 1:
        return [3] if B_rem <= Fraction(5, 6) else [0, 1, 2, 3]
    if s2 == 4 and s3 == 1:
        return [4]
    if s2 == 1 and s3 == 2:
        return [2] if B_rem <= Fraction(3, 4) else [0, 1, 2]
    if s2 == 2 and s3 == 2:
        return [4] if B_rem <= Fraction(11, 12) else [2, 3, 4]
    if s2 == 1 and s3 == 3:
        return [3]
    raise AssertionError(f"Unreachable (s2, s3) = ({s2}, {s3})")


def I_ub_unitbin_exact(t: int, p: int) -> Fraction:
    """100% rigorous exact Fraction upper bound on Parabolic Cauchy Contour integral I(t, p)."""
    assert t >= 2 and p >= 3
    tfac = math.factorial(t)
    # 1. Left arc x in [1-p, 0]: bin w in [0, 1] + unit x-bins [-(k+1), -k] for k=0..p-3
    I_left = Fraction(0)
    den_w0 = (p - 2) * p
    for j in range(2, t + 1):
        w_star = max(0, min(1, j - p - 1))
        d2 = (w_star + p + 1 - j) ** 2 + 4 * p * (j - 1)
        den_w0 *= math.isqrt(d2)
    I_left += Fraction(4 * (math.isqrt(p) + 1) * tfac, 6 * den_w0)
    for k in range(p - 2):
        w_lo = p - 2 - k
        dz_ub = Fraction(math.isqrt((w_lo + p) * 100 // w_lo) + 1, 10)
        y2 = 4 * p * w_lo
        den_k = 1
        for j in range(t + 1):
            dx = j + k
            den_k *= math.isqrt(dx * dx + y2)
        I_left += Fraction(tfac, den_k) * dz_ub / 3
    # 2. Middle arc x in [0, t]: exact unit bins [k, k+1]
    I_mid = Fraction(0)
    for k in range(t):
        y2 = 4 * p * (k + p - 1)
        den_lb = 1
        for j in range(t + 1):
            dx = (k - j) if j <= k else (j - k - 1)
            den_lb *= math.isqrt(dx * dx + y2)
        dz_ub = Fraction(2) if k == 0 else Fraction(3, 2)
        I_mid += Fraction(tfac, den_lb) * dz_ub / 3
    # 3. Right arc x in [t, t+p+1]
    y2_r = 4 * p * (t + p - 1)
    den_r = 1
    for j in range(t + 1):
        dx = t - j
        den_r *= math.isqrt(dx * dx + y2_r)
    I_right = Fraction(tfac * (p + 1), den_r) * Fraction(3, 2) / 3
    # 4. Vertical chord x = t + p + 1
    L_vert = 4 * (math.isqrt(p * (t + 2 * p)) + 1)
    I_vert = Fraction(L_vert * tfac * math.factorial(p), 6 * math.factorial(t + p + 1))
    return I_left + I_mid + I_right + I_vert


def I_ub_3line_exact(t: int, p: int) -> Fraction:
    """3-line closed-form exact Fraction upper bound on I(t, p) valid for all t >= 200 (p = (t+3)//4)."""
    I_left = Fraction(p * math.factorial(p - 2) * math.factorial(p + 1), math.factorial(2 * p))
    y_lb = math.isqrt(4 * p * (p - 1))
    I_mid = Fraction(4 * (t + 3 * p) * math.factorial(t), 6 * (y_lb ** (t + 1)))
    L_vert = 4 * (math.isqrt(p * (t + 2 * p)) + 1)
    I_vert = Fraction(L_vert * math.factorial(t) * math.factorial(p), 6 * math.factorial(t + p + 1))
    return I_left + I_mid + I_vert


def cosh_ub_exact(x: Fraction, terms: int = 20) -> Fraction:
    s, term = Fraction(0), Fraction(1)
    for k in range(terms):
        s += term
        term = term * x * x / ((2 * k + 1) * (2 * k + 2))
    ratio = x * x / ((2 * terms + 1) * (2 * terms + 2))
    assert ratio < 1
    return s + term / (1 - ratio)


def sqrt_ub_exact(n: int, scale: int = 10**6) -> Fraction:
    v = math.isqrt(n * scale * scale)
    if v * v < n * scale * scale:
        v += 1
    return Fraction(v, scale)


def sieve_spf(n: int) -> list[int]:
    spf = list(range(n + 1))
    for i in range(2, math.isqrt(n) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def verify_proth(p: int, k: int, e: int, a: int = 3) -> None:
    """100% deterministic Tier-0 primality proof via Proth's Theorem (1878)."""
    assert k > 0 and (k % 2 == 1) and k < (1 << e)
    assert p == k * (1 << e) + 1
    assert pow(a, (p - 1) >> 1, p) == p - 1


def classify_prime_exact(p: int, N: int) -> tuple[str, int]:
    """Exact integer-power band classification for prime p <= sqrt(N) (zero floats/logs!)."""
    assert p >= 2 and p * p <= N
    if pow(p, A_E.denominator) > pow(N, A_E.numerator):
        return ("E2", 0)
    for i in range(NB - 1, -1, -1):
        a_lo = BANDS[i][1]
        if pow(p, a_lo.denominator) > pow(N, a_lo.numerator):
            return ("TOP", i)
    for j in range(L_FIN):
        if pow(p, D0 * (2 ** (j + 1))) > N:
            return ("FIN", j)
    Dm = D0 * (2 ** L_FIN)
    m = 0
    while True:
        rm = Dm // (2 * D0 * (2 ** m))
        D_next = (25 * rm * rm) // 4
        if pow(p, D_next) > N:
            return ("INF", m)
        Dm = D_next
        m += 1


# =============================================================================
# SHARED OPERATOR EVALUATOR (USED BY SUITE 1E, 1F, 3B, 4B, 4C)
# =============================================================================
def build_operator_tables():
    w_exact = [Fraction(x, Q_W) for x in W_NUM]
    w_cert = [A_CERT * x for x in w_exact]
    phi_V_poly = cheb_T_poly_exact(DV_MAX, K0)
    chs_exact, chs_diff = [], []
    for _, a_lo, a_hi in BANDS:
        sm = int(Fraction(1) / a_lo)
        if sm * a_lo >= 1:
            sm -= 1
        tm = int(Fraction(1, 2) / a_hi)
        phi_b = cheb_T_poly_exact(tm, Fraction(sm)) if tm >= 2 else None
        vals_s = []
        for s in range(sm + 1):
            if s == 0:
                vals_s.append([Fraction(0)] * (tm + 1))
            elif tm == 1:
                vals_s.append([Fraction(1), Fraction(s)])
            else:
                sf = Fraction(s)
                row = [Fraction(1)]
                for m in range(1, tm + 1):
                    val = Fraction(0)
                    for c in reversed(phi_b[m]):
                        val = val * sf + c
                    row.append(val)
                vals_s.append(row)
        chs_exact.append(vals_s)
        diffs = [[Fraction(0)] * (tm + 1) for _ in range(sm + 1)]
        for m in range(tm + 1):
            row = [vals_s[s][m] for s in range(sm + 1)]
            for k in range(sm + 1):
                diffs[k][m] = row[0]
                row = [row[i + 1] - row[i] for i in range(len(row) - 1)]
        chs_diff.append(diffs)
    layers_meta = []
    for j in range(L_FIN):
        K_j = D0 * (2 ** (j + 1)) - 1
        r_j = min(2 ** j, max(1, math.isqrt(int(C_FIN * C_FIN * K_j))))
        layers_meta.append((K_j, r_j))
    return w_exact, w_cert, phi_V_poly, chs_exact, chs_diff, layers_meta


def build_certified_Zw_and_w(N: int, w_cert_f: list[float], chs_f: list[list[list[float]]], layers_meta: list[tuple[int, int]]) -> tuple[list[float], list[float]]:
    """Direct real-integer Mobius-inverted construction of w[2..sqrt(N)] and Z_w[1..N-1]."""
    S = math.isqrt(N)
    spf = sieve_spf(N)
    p_band = {p: classify_prime_exact(p, N) for p in range(2, S + 1) if spf[p] == p}
    is_sqf = bytearray(b"\x01") * (S + 1)
    mu = [1] * (S + 1)
    for p in range(2, S + 1):
        if spf[p] == p:
            for m in range(p, S + 1, p):
                mu[m] = -mu[m]
            for m in range(p * p, S + 1, p * p):
                is_sqf[m] = 0
                mu[m] = 0

    def psi_f(r: int, K: int, s: int) -> float:
        if s == 0:
            return 0.0
        if r == 1:
            return float(s)
        x0 = (K + 1.0) / (K - 1.0)
        u = (K + 1.0 - 2.0 * s) / (K - 1.0)
        t0v = math.cosh(r * math.acosh(x0))
        tuv = math.cos(r * math.acos(max(-1.0, min(1.0, u))))
        return (t0v - tuv) / (t0v - 1.0)

    b2_set = set(B2_IDXS)
    gf = float(G_CERT)
    Zf = [0.0] * (S + 1)
    for d in range(2, S + 1):
        if not is_sqf[d]:
            continue
        ps, x = [], d
        while x > 1:
            p = spf[x]
            ps.append(p)
            x //= p
        mE, ss = 0, [0] * NB
        fin_cnt: dict[int, int] = {}
        inf_cnt: dict[int, int] = {}
        p2s, p3s = [], []
        for p in ps:
            knd, idx_b = p_band[p]
            if knd == "E2":
                mE += 1
            elif knd == "TOP":
                ss[idx_b] += 1
                if idx_b in b2_set:
                    p2s.append(p)
                elif idx_b == B3_IDX:
                    p3s.append(p)
            elif knd == "FIN":
                fin_cnt[idx_b] = fin_cnt.get(idx_b, 0) + 1
            else:
                inf_cnt[idx_b] = inf_cnt.get(idx_b, 0) + 1
        e23 = sum(1 for a in p2s for b in p3s if a * b <= S)
        V = sum(psi_f(layers_meta[j][1], layers_meta[j][0], c) for j, c in fin_cnt.items())
        if inf_cnt:
            pr = 1.0
            for mi, uc in inf_cnt.items():
                Dm = D0 * (2 ** L_FIN)
                for st in range(mi):
                    rm = Dm // (2 * D0 * (2 ** st))
                    Dm = (25 * rm * rm) // 4
                rm = Dm // (2 * D0 * (2 ** mi))
                Km = (25 * rm * rm) // 4 - 1
                pr *= (1.0 - psi_f(rm, Km, uc) / float(M_INF))
            V += float(M_INF) * (1.0 - pr)
        chV = [0.0] * (DV_MAX + 1) if V == 0.0 else [1.0]
        if V > 0.0:
            u = 1.0 - 2.0 * V / float(K0)
            tp, tc = 1.0, u
            chV.append(tc - 1.0)
            for _ in range(2, DV_MAX + 1):
                tp, tc = tc, 2.0 * u * tc - tp
                chV.append(tc - 1.0)
        val = mE * gf
        for idx_m, m in enumerate(MONS):
            wm = w_cert_f[idx_m]
            if wm == 0.0:
                continue
            if m == "SHARP_23":
                val += wm * e23
            else:
                v = chV[m[0]] if m[0] > 0 else 1.0
                if v == 0.0:
                    continue
                for i in range(NB):
                    mi_v = m[i + 1]
                    if mi_v > 0:
                        v *= chs_f[i][ss[i]][mi_v]
                        if v == 0.0:
                            break
                val += wm * v
        Zf[d] = val
    w_tab = [0.0] * (S + 1)
    for u in range(2, S + 1):
        if is_sqf[u]:
            zu = Zf[u]
            for d in range(u, S + 1, u):
                if is_sqf[d]:
                    w_tab[d] += mu[d // u] * zu
    Zw = [0.0] * N
    Zw[1] = 1.0
    for d in range(2, S + 1):
        wd = w_tab[d]
        if wd != 0.0:
            for n in range(2 * d, N, d):
                Zw[n] += wd
    return Zw, w_tab


# =============================================================================
# SUITE 1 (OBJECTIVE N1): SHATTERING 1/6 AND 1/4 FOR ALL N >= 5
# =============================================================================
def run_suite_1(w_exact, w_cert, phi_V_poly, chs_exact, chs_diff, layers_meta):
    t0 = time.time()
    print("=" * 84)
    print("SUITE 1 (OBJECTIVE N1): ALL-N >= 5 OPERATOR SHATTERING 1/6 AND 1/4")
    print(f"  Certified gap: g_cert = {G_CERT} = {float(G_CERT):.6f} > 1/4 = 0.250000 (buf = {BUF})")
    print("=" * 84)

    # 1A. Exact Fraction infinite-tail induction (L=7, D_0^inf=3072, C_inf=2/5, M_inf=7) [CRITICAL-4 FIX]
    # Proves D_m >= 3072 * 4^m * 2^(2^m - 1), r_m >= 64 * 2^m, and D_{m+1} > 8 * D_m for ALL m >= 0!
    c_ind = Fraction(25, 4) * (Fraction(63, 64) ** 2) / 2304
    ratio_ind = (3072 * c_ind) / 8
    assert ratio_ind == Fraction(33075, 32768) > 1
    assert (ratio_ind - 1) * 24576 > 1  # slack >= 921/4 = 230.25 > 1 absorbs floor -1 for ALL m >= 0!
    Dm = D0 * (2 ** L_FIN)
    assert Dm == 3072
    inf_seq = []
    for m in range(8):
        lb_m = 3072 * (4 ** m) * (2 ** ((2 ** m) - 1))
        assert Dm >= lb_m
        rm = Dm // (2 * D0 * (2 ** m))
        assert rm >= 64 * (2 ** m)
        D_next = (25 * rm * rm) // 4
        q_m = Fraction(D_next, Dm)
        assert q_m > 8
        assert Fraction(18 * rm + 2, D_next - 1) < Fraction(1, 20)
        inf_seq.append((m, Dm, rm, D_next, float(q_m)))
        Dm = D_next
    x_arg = 2 * C_INF  # 4/5
    ch0_lb = Fraction(1) + x_arg**2 / 2 + x_arg**4 / 24 + x_arg**6 / 720
    M_ub = (ch0_lb + 1) / (ch0_lb - 1)
    assert M_ub < M_INF
    # Exact Fraction verification of universal parabolic contour constant 2.06 * C_inf = 103/125 [CRITICAL-2 FIX]:
    # For ALL m >= 0, u <= 12*r_m, p = ceil(u/4): K_m - 1 >= (25/4)*r_m^2*(1 - 11/102400) and Y^2 <= 1154/25598,
    # hence (2*r_m*sigma/sqrt(p))^2 <= (4/5)^2 / ((1 - 11/102400) * (1 - 1154/25598)) < (103/125)^2!
    contour_sq_ub = (Fraction(4, 5) ** 2) / ((1 - Fraction(11, 102400)) * (1 - Fraction(1154, 25598)))
    assert contour_sq_ub < Fraction(103, 125) ** 2
    print(f"  [1A PASS] Infinite tail (L=7, C_inf=2/5, M_inf=7): D_m >= 3072*4^m*2^(2^m-1), r_m >= 64*2^m, D_{{m+1}} > 8*D_m (ind_ratio=33075/32768 > 1),")
    print(f"            M_m < {float(M_ub):.6f} < 7, 18*r_m/K_m <= 0.0451 < 0.05, universal contour const sqrt({float(contour_sq_ub):.6f}) < 103/125 = 2.06*C_inf!")

    # 1B. Exact outward-rounded integer DP for K_max(b_rem)
    B_unit = D0 * (2 ** L_FIN)
    DP_SCALE = 10**4
    dp_int = [0] * (B_unit + 1)
    for j in range(L_FIN):
        K_j, r_j = layers_meta[j]
        max_s = K_j if r_j <= 16 else min(K_j, 40)
        M_j, pvals_j = psi_exact_M_and_vals(r_j, K_j, max_s)
        cost_unit = 2 ** (L_FIN - 1 - j)
        best_s, cur_max = [], 0
        for s in range(1, max_s + 1):
            v = pvals_j[s]
            vi = (v.numerator * DP_SCALE + v.denominator - 1) // v.denominator
            if vi > cur_max:
                cur_max = vi
                best_s.append((s * cost_unit, vi))
        if max_s < K_j:
            mi = (M_j.numerator * DP_SCALE + M_j.denominator - 1) // M_j.denominator
            if mi > cur_max:
                best_s.append(((max_s + 1) * cost_unit, mi))
        new_dp = dp_int[:]
        for cost, val in best_s:
            if cost > B_unit:
                continue
            for B in range(cost, B_unit + 1):
                nv = dp_int[B - cost] + val
                if nv > new_dp[B]:
                    new_dp[B] = nv
        dp_int = new_dp
    M_inf_int = (M_INF.numerator * DP_SCALE + M_INF.denominator - 1) // M_INF.denominator
    dp_all = [Fraction(v + M_inf_int, DP_SCALE) for v in dp_int]
    assert dp_all[B_unit - 1] <= K0
    print(f"  [1B PASS] Exact outward-rounded DP: K_max(1) = {float(dp_all[B_unit-1]):.5f} <= K_0 = {float(K0)}!")

    # 1C. Exact Fraction 2-piece [1, 3] U [3, K_max] Bernstein over ALL 6,481 integer states
    def poly_V_for_state_raw(ss: list[int], e23: int) -> list[Fraction]:
        c_pow = [Fraction(0)] * (DV_MAX + 1)
        for idx, m in enumerate(MONS):
            wi = w_exact[idx]
            if wi == 0:
                continue
            if m == "SHARP_23":
                if e23:
                    c_pow[0] += wi * e23
            else:
                prod = wi
                for i in range(NB):
                    mi = m[i + 1]
                    if mi > 0:
                        v = chs_exact[i][ss[i]][mi]
                        if v == 0:
                            prod = Fraction(0)
                            break
                        prod *= v
                if prod == 0:
                    continue
                mV = m[0]
                if mV == 0:
                    c_pow[0] += prod
                else:
                    for p, cp in enumerate(phi_V_poly[mV]):
                        c_pow[p] += prod * cp
        return c_pow

    def poly_V_for_state(ss: list[int], e23: int) -> list[Fraction]:
        return [A_CERT * c for c in poly_V_for_state_raw(ss, e23)]

    all_states: list[tuple[int, list[int], int, Fraction]] = []
    b23_set = set(B2_IDXS) | {B3_IDX}

    def enum_states(idx: int, rem: Fraction, ss: list[int], lim: Fraction, mE_int: int):
        if idx == NB:
            s2 = sum(ss[i] for i in B2_IDXS)
            s3 = ss[B3_IDX]
            B_rem_23 = lim - sum(ss[i] * BANDS[i][1] for i in range(NB) if i not in b23_set)
            e_list = e23_range_exact(s2, s3, B_rem_23)
            B_lim = int(rem * B_unit)
            if Fraction(B_lim, B_unit) >= rem:
                B_lim -= 1
            K_max = dp_all[B_lim] if B_lim > 0 else M_INF
            for e23 in e_list:
                all_states.append((mE_int, ss[:], e23, K_max))
            return
        a_lo = BANDS[idx][1]
        hi = int(rem / a_lo)
        if hi * a_lo >= rem:
            hi -= 1
        for s in range(hi + 1):
            enum_states(idx + 1, rem - s * a_lo, ss + [s], lim, mE_int)

    for mE_int in (2, 1, 0):
        lim = Fraction(1) - mE_int * A_E
        if lim > 0:
            enum_states(0, lim, [], lim, mE_int)
    assert len(all_states) == 6481

    lo_req, hi_req = G_CERT + BUF, Fraction(1) - BUF
    t_b = time.time()
    min_cert, max_cert = Fraction(99), Fraction(-99)
    for mE_int, ss, e23, K_max in all_states:
        q_pow = poly_V_for_state(ss, e23)
        q_pow[0] += mE_int * G_CERT
        if any(ss):
            v0 = q_pow[0]
            assert lo_req <= v0 <= hi_req
            min_cert = min(min_cert, v0)
            max_cert = max(max_cert, v0)
        ok, mn, mx = bernstein_cert_2piece(q_pow, K_max, lo_req, hi_req, max_depth=14)
        assert ok, f"Bernstein FAIL on {(mE_int, ss, e23)}"
        min_cert = min(min_cert, mn)
        max_cert = max(max_cert, mx)
    print(f"  [1C PASS] Exact Fraction 2-piece [1,3] U [3,K_max] Bernstein over ALL 6,481 states ({time.time()-t_b:.2f}s):")
    print(f"            Z_full in [{float(min_cert):.6f}, {float(max_cert):.6f}] subset [{lo_req}, {hi_req}] => g_cert = {G_CERT} = {float(G_CERT):.6f} > 1/4!")

    # 1D. Complete Multivariate Self-Exclusion Certification to Infinity
    t_se = time.time()

    def Z_full_exact(V: Fraction, ss: list[int], e23: int) -> Fraction:
        cp = poly_V_for_state(ss, e23)
        val = Fraction(0)
        for c in reversed(cp):
            val = val * V + c
        return val

    # 1D(i) Pure Top SE (65 + 2 exact Fraction tuples)
    se_top_min, se_top_max, se_top_cnt = Fraction(99), Fraction(-99), 0

    def check_top_se(idx: int, rem: Fraction, kk: list[int]):
        nonlocal se_top_min, se_top_max, se_top_cnt
        if idx == NB:
            tot = sum(kk)
            if tot >= 2:
                val_se = Fraction(0)

                def enum_sub(pos: int, jj: list[int], coeff: int):
                    nonlocal val_se
                    if pos == NB:
                        if any(jj) and jj != kk:
                            e23_s = sum(jj[i] for i in B2_IDXS) * jj[B3_IDX]
                            val_se += (-((-1) ** (tot - sum(jj))) * coeff) * Z_full_exact(Fraction(0), jj, e23_s)
                        return
                    for jv in range(kk[pos] + 1):
                        enum_sub(pos + 1, jj + [jv], coeff * math.comb(kk[pos], jv))

                enum_sub(0, [], 1)
                se_top_min = min(se_top_min, val_se)
                se_top_max = max(se_top_max, val_se)
                se_top_cnt += 1
                assert G_CERT <= val_se <= 1
            return
        a_hi = BANDS[idx][2]
        for kv in range(int(rem / a_hi) + 1):
            check_top_se(idx + 1, rem - kv * a_hi, kk + [kv])

    check_top_se(0, Fraction(1, 2), [])
    for b2i in B2_IDXS:
        v23 = Z_full_exact(Fraction(0), [1 if i == b2i else 0 for i in range(NB)], 0) + Z_full_exact(Fraction(0), [1 if i == B3_IDX else 0 for i in range(NB)], 0)
        assert G_CERT <= v23 <= 1
        se_top_min = min(se_top_min, v23)
        se_top_max = max(se_top_max, v23)
    print(f"  [1D-i PASS] Pure top SE ({se_top_cnt}+{len(B2_IDXS)} exact Fraction tuples): [{float(se_top_min):.6f}, {float(se_top_max):.6f}]")

    # 1D(ii) ALL 7 finite layers L_0..L_6, ALL t=2..12*r_j (up to t=456!) via exact 10^200 integer intervals!
    c_P = poly_V_for_state([0] * NB, 0)
    B_IV = 10**200

    def frac_iv(q: Fraction) -> tuple[int, int]:
        num, den = q.numerator * B_IV, q.denominator
        lo = num // den
        return lo, (lo if num % den == 0 else lo + 1)

    def iv_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def iv_sub(a, b):
        return (a[0] - b[1], a[1] - b[0])

    def iv_mul(a, b):
        p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        return (min(p) // B_IV, (max(p) + B_IV - 1) // B_IV)

    def iv_div_pos(a, b):
        lo = (a[0] * B_IV) // b[1] if a[0] >= 0 else (a[0] * B_IV) // b[0]
        hi_num, hi_den = a[1] * B_IV, (b[0] if a[1] >= 0 else b[1])
        return (lo, (hi_num + hi_den - 1) // hi_den)

    def cheb_iv(deg: int, x_iv: tuple[int, int]) -> tuple[int, int]:
        """Exact O(log deg) Chebyshev doubling in outward-rounded integer intervals (zero wrapping!)."""
        if deg == 0:
            return (B_IV, B_IV)
        if deg == 1:
            return x_iv
        tk, tk1 = (B_IV, B_IV), x_iv
        for bit in bin(deg)[2:]:
            if bit == "0":
                q = iv_mul(tk, tk)
                t2k = iv_sub((2 * q[0], 2 * q[1]), (B_IV, B_IV))
                p = iv_mul(tk, tk1)
                t2k1 = iv_sub((2 * p[0], 2 * p[1]), x_iv)
                tk, tk1 = t2k, t2k1
            else:
                p = iv_mul(tk, tk1)
                t2k1 = iv_sub((2 * p[0], 2 * p[1]), x_iv)
                q = iv_mul(tk1, tk1)
                t2k2 = iv_sub((2 * q[0], 2 * q[1]), (B_IV, B_IV))
                tk, tk1 = t2k1, t2k2
        return tk

    cP_iv = [frac_iv(c) for c in c_P]
    g_lo_B = (G_CERT.numerator * B_IV + G_CERT.denominator - 1) // G_CERT.denominator
    fin_se_lo, fin_se_hi, tot_fin_checks = 10 * B_IV, -10 * B_IV, 0
    fin_q1v1_lo, fin_q1v1_hi, tot_q1v1_checks = 10 * B_IV, -10 * B_IV, 0
    SHIFT_C = 3  # Exact integer shift center g_j(s) = psi_j(s) - 3 (100% algebraically exact Taylor recentering!)
    M_fin_sh_ub: dict[tuple[int, int], Fraction] = {}
    for j in range(L_FIN):
        K_j, r_j = layers_meta[j]
        Tmax = min(K_j, 12 * r_j)
        x0_iv = frac_iv(Fraction(K_j + 1, K_j - 1))
        T0_iv = cheb_iv(r_j, x0_iv)
        den_iv = iv_sub(T0_iv, (B_IV, B_IV))
        psi_j_ivs = [(0, 0)]
        Pvals = [(0, 0)]
        acc1 = cP_iv[DV_MAX]
        for p in range(DV_MAX - 1, -1, -1):
            acc1 = iv_add(acc1, cP_iv[p])
        P1vals = [acc1]
        for s in range(1, Tmax + 1):
            if r_j == 1:
                psi_iv = (s * B_IV, s * B_IV)
            else:
                u_iv = frac_iv(Fraction(K_j + 1 - 2 * s, K_j - 1))
                psi_iv = iv_div_pos(iv_sub(T0_iv, cheb_iv(r_j, u_iv)), den_iv)
            psi_j_ivs.append(psi_iv)
            acc = cP_iv[DV_MAX]
            acc_p1 = cP_iv[DV_MAX]
            psi_p1 = iv_add(psi_iv, (B_IV, B_IV))
            for p in range(DV_MAX - 1, -1, -1):
                acc = iv_add(iv_mul(acc, psi_iv), cP_iv[p])
                acc_p1 = iv_add(iv_mul(acc_p1, psi_p1), cP_iv[p])
            Pvals.append(acc)
            P1vals.append(acc_p1)
        # Single-layer SE: t = 2..Tmax
        row = Pvals[:]
        for t in range(1, Tmax + 1):
            row = [iv_sub(row[i + 1], row[i]) for i in range(len(row) - 1)]
            if t >= 2:
                se_iv = iv_sub(Pvals[t], row[0])
                assert se_iv[0] >= g_lo_B and se_iv[1] <= B_IV
                fin_se_lo = min(fin_se_lo, se_iv[0])
                fin_se_hi = max(fin_se_hi, se_iv[1])
                tot_fin_checks += 1
        # Exact 1-variable Finite x Single-Inf (r=1, q=1, v_1=1): Z_w = P(psi_j(u)+1) - Delta^u[P(psi_j+1)-P(psi_j)](0) for ALL u=1..Tmax [CRITICAL-1 FIX]!
        Dvals = [iv_sub(P1vals[s], Pvals[s]) for s in range(Tmax + 1)]
        row_d = Dvals[:]
        for u in range(1, Tmax + 1):
            row_d = [iv_sub(row_d[i + 1], row_d[i]) for i in range(len(row_d) - 1)]
            se_q1v1 = iv_sub(P1vals[u], row_d[0])
            assert se_q1v1[0] >= g_lo_B and se_q1v1[1] <= B_IV
            fin_q1v1_lo = min(fin_q1v1_lo, se_q1v1[0])
            fin_q1v1_hi = max(fin_q1v1_hi, se_q1v1[1])
            tot_q1v1_checks += 1
        # Exact outward-rounded Fraction upper bounds M_fin_sh_ub[(j, a)] >= max_{1<=u<=Tmax} |Delta^u[(psi_j - 3)^a](0)| [CRITICAL-1 FIX]!
        g_j_ivs = [(iv[0] - SHIFT_C * B_IV, iv[1] - SHIFT_C * B_IV) for iv in psi_j_ivs]
        pows = [(B_IV, B_IV)] * (Tmax + 1)
        for a in range(1, DV_MAX + 1):
            pows = [iv_mul(pows[s], g_j_ivs[s]) for s in range(Tmax + 1)]
            row_a = pows[:]
            mx_int = 0
            for u in range(1, Tmax + 1):
                row_a = [iv_sub(row_a[i + 1], row_a[i]) for i in range(len(row_a) - 1)]
                v_ub = max(abs(row_a[0][0]), abs(row_a[0][1]))
                if v_ub > mx_int:
                    mx_int = v_ub
            # Round outward to clean denominator 10^9 so downstream Fraction arithmetic stays lightning fast!
            M_fin_sh_ub[(j, a)] = Fraction((mx_int * 10**9 + B_IV - 1) // B_IV, 10**9)
    print(f"  [1D-ii PASS] ALL 7 finite layers L_0..L_6, ALL t=2..12*r_j ({tot_fin_checks} exact 10^200 int-interval checks, up to t=456): [{fin_se_lo/B_IV:.6f}, {fin_se_hi/B_IV:.6f}]")
    print(f"               + Fin(r=1) x Inf(q=1,v1=1) ({tot_q1v1_checks} exact checks): [{fin_q1v1_lo/B_IV:.6f}, {fin_q1v1_hi/B_IV:.6f}] & exact shifted M_fin_sh_ub(j,a) (c={SHIFT_C}) built!")

    # 1D(iii) Exact Fraction Parabolic Cauchy Contour (2.06*C_inf = 103/125) & Uniform Infinite-Band Contraction [CRITICAL-2, CRITICAL-3, MODERATE-1 FIX]
    beta_ub = TH_INF / (ch0_lb - 1)
    rho_exact = [Fraction(0)] + [Fraction(1) - (Fraction(1) - TH_INF) ** b for b in range(1, DV_MAX + 1)]
    cP_abs = [abs(x) for x in c_P]
    # Direct exact int-interval verification for m=0,1,2,3,4,5 (r_5 = 14964862953730, only 44 doubling steps!) for u=1..30 [CRITICAL-3 FIX]!
    D4 = (25 * 86325 * 86325) // 4
    r4 = D4 // (48 * 16)
    D5 = (25 * r4 * r4) // 4
    r5 = D5 // (48 * 32)
    D6 = (25 * r5 * r5) // 4
    assert r4 == 60644577 and r5 == 14964862953730 and D6 - 1 > 10**27
    rho2_ub = [Fraction(0)] * (DV_MAX + 1)
    inf_single_lo, inf_single_hi = Fraction(99), Fraction(-99)
    for m_idx, rm, Km in ((0, 64, 25599), (1, 266, 442224), (2, 2303, 33148805), (3, 86325, D4 - 1), (4, r4, D5 - 1), (5, r5, D6 - 1)):
        x0_iv = frac_iv(Fraction(Km + 1, Km - 1))
        T0_iv = cheb_iv(rm, x0_iv)
        den_iv = iv_sub(T0_iv, (B_IV, B_IV))
        pv_iv = [(0, 0)]
        for s in range(1, 31):
            u_iv = frac_iv(Fraction(Km + 1 - 2 * s, Km - 1))
            pv_iv.append(iv_div_pos(iv_sub(T0_iv, cheb_iv(rm, u_iv)), den_iv))
        # Single-band SE for t=2..30
        Pvals = [(0, 0)]
        for s in range(1, 31):
            acc = cP_iv[DV_MAX]
            for p in range(DV_MAX - 1, -1, -1):
                acc = iv_add(iv_mul(acc, pv_iv[s]), cP_iv[p])
            Pvals.append(acc)
        row = Pvals[:]
        for t in range(1, 31):
            row = [iv_sub(row[i + 1], row[i]) for i in range(len(row) - 1)]
            if t >= 2:
                se_iv = iv_sub(Pvals[t], row[0])
                assert se_iv[0] >= g_lo_B and se_iv[1] <= B_IV
                inf_single_lo = min(inf_single_lo, Fraction(se_iv[0], B_IV))
                inf_single_hi = max(inf_single_hi, Fraction(se_iv[1], B_IV))
        # |B_{m,b}(u)| for b=1..12, u=1..30
        th_iv = frac_iv(TH_INF)
        for b in range(1, DV_MAX + 1):
            seq = [(B_IV, B_IV)]
            for s in range(1, 31):
                base = iv_sub((B_IV, B_IV), iv_mul(th_iv, pv_iv[s]))
                pw = (B_IV, B_IV)
                for _ in range(b):
                    pw = iv_mul(pw, base)
                seq.append(pw)
            r_b = seq[:]
            for u in range(1, 31):
                r_b = [iv_sub(r_b[i + 1], r_b[i]) for i in range(len(r_b) - 1)]
                abs_ub = Fraction(max(abs(r_b[0][0]), abs(r_b[0][1])), B_IV)
                if u >= 2:
                    assert abs_ub < rho_exact[b] * Fraction(85, 100)
                    rho2_ub[b] = max(rho2_ub[b], abs_ub)
    # Rigorous uniform perturbation for ALL m >= 6 anchored to m=5 (r5, K5 = D6 - 1) with triangle factor 2,
    # rigorous term bound k^3/(3*r5^2) + 3*k/(K5-1), AND explicit k >= 35 geometric tail [CRITICAL-3 FIX]!
    r5_sq, K5 = r5 * r5, D6 - 1
    assert (1 + Fraction(9, 4 * (K5 - 1))) ** 35 - 1 < Fraction(3 * 35, K5 - 1)
    # Note: s <= 30 => s - 1 <= 29, so argument is 16*29/25; sum k=1..34 + explicit tail k >= 35
    X_30 = Fraction(16 * 29, 25)
    err_T_30 = sum((X_30 ** k) / math.factorial(2 * k) * (Fraction(k ** 3, 3 * r5_sq) + Fraction(3 * k, K5 - 1)) for k in range(1, 35))
    tail_ratio_35 = X_30 / (71 * 72)
    assert tail_ratio_35 < Fraction(1, 100)
    err_T_tail = 2 * ((X_30 ** 35) / math.factorial(70)) / (1 - tail_ratio_35)
    err_T0_5 = sum((Fraction(16, 25) ** k) / math.factorial(2 * k) * (Fraction(k ** 3, 3 * r5_sq) + Fraction(3 * k, K5 - 1)) for k in range(1, 25))
    err_T0_tail = 2 * ((Fraction(16, 25) ** 25) / math.factorial(50)) / (1 - Fraction(16, 25 * 51 * 52))
    err_psi_m5 = (err_T_30 + err_T_tail + 7 * (err_T0_5 + err_T0_tail)) / (ch0_lb - 1)
    lip_P_7 = sum(s * cP_abs[s] * (7 ** (s - 1)) for s in range(1, DV_MAX + 1))
    pert_P_m6 = 2 * (2 ** 29) * lip_P_7 * err_psi_m5
    pert_B_m6 = 2 * (2 ** 29) * Fraction(12, 7) * err_psi_m5
    assert pert_P_m6 < Fraction(1, 10**10) and pert_B_m6 < Fraction(1, 10**10)
    for b in range(1, DV_MAX + 1):
        # Round rho2_ub[b] outward cleanly to 10^9 denominator (covering ALL u=2..29 for ALL m>=0!)
        r2_tot = rho2_ub[b] + Fraction(1, 10**10)
        rho2_ub[b] = Fraction((r2_tot.numerator * 10**9 + r2_tot.denominator - 1) // r2_tot.denominator, 10**9)
        assert rho2_ub[b] < rho_exact[b]
    # Exact Fraction Parabolic Cauchy Contour with RIGOROUS 103/125 = 2.06*C_inf for u = 15..200 [CRITICAL-2 FIX]!
    worst_B_rat = Fraction(0)
    worst_P_inf_tail = Fraction(0)
    for u in range(15, 201):
        if u == 200:
            p = 50
        elif u >= 30:
            p = max(8, min(28, (u + 2) // 4))
        elif u >= 20:
            p = max(7, min(28, (u + 2) // 4))
        else:
            p = max(7, u // 2)
        I_ub = I_ub_unitbin_exact(u, p)
        Cp_ub = cosh_ub_exact(Fraction(103, 125) * sqrt_ub_exact(p), terms=24)
        F_ub = Fraction(1) + beta_ub * (Cp_ub - ch0_lb)
        for b in range(1, DV_MAX + 1):
            bd = (F_ub ** b) * I_ub
            assert bd < rho_exact[b], f"FAIL B_{b}({u}): {float(bd)} >= {float(rho_exact[b])}"
            worst_B_rat = max(worst_B_rat, bd / rho_exact[b])
            if u >= 30:
                bd_out = Fraction((bd.numerator * 10**9 + bd.denominator - 1) // bd.denominator, 10**9)
                rho2_ub[b] = max(rho2_ub[b], bd_out)
        if u >= 30:
            Psi_ub = (ch0_lb + Cp_ub) / (ch0_lb - 1)
            P_bd = sum(cP_abs[s] * (Psi_ub ** s) for s in range(1, DV_MAX + 1)) * I_ub
            assert P_bd < BUF
            worst_P_inf_tail = max(worst_P_inf_tail, P_bd)
    # Term-by-term closed-form 3-line block bound for ALL u >= 201 (blocks u in {4p-3..4p}, p >= 51) [CRITICAL-2 & MODERATE-1 FIX]!
    p0 = 51
    Cp_51 = cosh_ub_exact(Fraction(103, 125) * sqrt_ub_exact(p0), terms=24)
    F_51 = Fraction(1) + beta_ub * (Cp_51 - ch0_lb)
    Psi_51 = (ch0_lb + Cp_51) / (ch0_lb - 1)
    I_L51 = Fraction(p0 * math.factorial(p0 - 2) * math.factorial(p0 + 1), math.factorial(2 * p0))
    y51 = math.isqrt(4 * p0 * (p0 - 1))  # == 2*p0 - 2 == 100
    I_M51 = Fraction(4 * (7 * p0) * math.factorial(4 * p0), 6 * (y51 ** (4 * p0 + 1)))
    I_V51 = Fraction(4 * (math.isqrt(p0 * (6 * p0)) + 1) * math.factorial(4 * p0 - 3) * math.factorial(p0), 6 * math.factorial(5 * p0 - 2))
    I_blk51 = I_L51 + I_M51 + I_V51
    b12_blk51 = (F_51 ** 12) * I_blk51
    P_blk51 = sum(cP_abs[s] * (Psi_51 ** s) for s in range(1, DV_MAX + 1)) * I_blk51
    assert b12_blk51 < rho_exact[1] and P_blk51 < BUF
    # Analytical term-by-term decay proof for ALL p >= 51 to infinity:
    # (1) (F(p+1)/F(p))^12 <= (Psi(p+1)/Psi(p))^12 <= exp(12 * (103/125) / (2 * sqrt(51))) < 2 (verified via exact Taylor!)
    #     Using 2*sqrt(51) > 1428/100 (since 1428^2 = 2039184 < 2040000 = 4*51*10^4):
    assert 1428 * 1428 < 4 * 51 * 10000
    exp_arg = Fraction(12 * 103, 125) / Fraction(1428, 100)
    # Exact upper bound on exp(x) for 0 < x < 1: sum_{k=0}^{15} x^k/k! + remainder
    exp_ub = sum((exp_arg ** k) / math.factorial(k) for k in range(16)) + (exp_arg ** 16) / (math.factorial(16) * (1 - exp_arg / 17))
    assert exp_ub < Fraction(2)  # < 2.000!
    # (2) Exact universal contraction of each of the 3 pieces for ALL p >= 51:
    #   I_left(p+1)/I_left(p) = (p+1)(p-1)(p+2) / (p(2p+1)(2p+2)) <= at p=51: < 26/100
    rat_L = Fraction((p0 + 1) * (p0 - 1) * (p0 + 2), p0 * (2 * p0 + 1) * (2 * p0 + 2))
    #   I_mid(4p+4, p+1)/I_mid(4p, p) = ((p+1)/p) * ((4p+4)(4p+3)(4p+2)(4p+1) / (16*p^4)) * (1 - 1/p)^{4p+1},
    #   with (1 - 1/p)^{4p+1} < e^{-4} < (sum_{k=0}^{14} 4^k/k!)^{-1} for ALL p >= 1, and rational prefix strictly decreasing in p!
    e4_lb = sum(Fraction(4 ** k, math.factorial(k)) for k in range(15))
    rat_M = Fraction(p0 + 1, p0) * Fraction((4 * p0 + 4) * (4 * p0 + 3) * (4 * p0 + 2) * (4 * p0 + 1), 16 * (p0 ** 4)) / e4_lb
    #   I_vert(4p+1, p+1)/I_vert(4p-3, p) <= ((p+2)/p) * (4p+1)(4p)(4p-1)(4p-2)(p+1) / ((5p+3)(5p+2)(5p+1)(5p)(5p-1)) < 9/100
    rat_V = Fraction(p0 + 2, p0) * Fraction((4 * p0 + 1) * (4 * p0) * (4 * p0 - 1) * (4 * p0 - 2) * (p0 + 1), (5 * p0 + 3) * (5 * p0 + 2) * (5 * p0 + 1) * (5 * p0) * (5 * p0 - 1))
    max_block_decay = exp_ub * max(rat_L, rat_M, rat_V)
    assert max_block_decay < Fraction(65, 100)  # strict geometric decay < 0.65 per 4-step block for ALL u >= 201 to infinity!
    b12_blk51_out = Fraction((b12_blk51.numerator * 10**9 + b12_blk51.denominator - 1) // b12_blk51.denominator, 10**9)
    for b in range(1, DV_MAX + 1):
        rho2_ub[b] = max(rho2_ub[b], b12_blk51_out)
    print(f"  [1D-iii PASS] Infinite-band uniform contraction & single-inf SE to infinity (rigorous 2.06*C_inf = 103/125, m=0..5 anchor):")
    print(f"                m>=6 pert: P<={float(pert_P_m6):.2e}, B<={float(pert_B_m6):.2e}; u=15..200 max(|B|/rho)={float(worst_B_rat):.5f} < 1;")
    print(f"                u>=201 3-line block p=51: b12<={float(b12_blk51):.5f} < 1/7, P<={float(P_blk51):.2e}, universal block decay <= {float(max_block_decay):.4f} < 0.65!")
    print(f"                Single-inf SE (t=2..30): [{float(inf_single_lo):.6f}, {float(inf_single_hi):.6f}]; t>=30 tail <= {float(worst_P_inf_tail):.3e} < buf={float(BUF)}!")

    # 1D(iv) Complete Multi-Infinite Proof for ALL q >= 2, ALL (u_1, ..., u_q) >= 1 to infinity!
    b_13_7 = poly_to_bernstein_exact(c_P, Fraction(13, 7), Fraction(7))
    ok_13_7, mn_13_7, mx_13_7 = bernstein_bisect_cert(b_13_7, Fraction(37, 100), Fraction(50, 100), max_depth=12)
    assert ok_13_7
    b_poly = [Fraction(0)] * (DV_MAX + 1)
    for p in range(1, DV_MAX + 1):
        mp = M_INF ** p
        for ell in range(p + 1):
            b_poly[ell] += c_P[p] * mp * math.comb(p, ell) * ((-1) ** ell)
    ub_q3 = sum(abs(b_poly[b]) * (rho_exact[b] ** 3) for b in range(1, DV_MAX + 1))
    ub_q2_u2 = sum(abs(b_poly[b]) * rho_exact[b] * rho2_ub[b] for b in range(1, DV_MAX + 1))
    z_q2_11 = 2 * sum(c_P[p] for p in range(1, DV_MAX + 1))
    assert G_CERT <= z_q2_11 <= 1
    assert mn_13_7 - ub_q2_u2 >= G_CERT and mx_13_7 + ub_q2_u2 <= 1
    assert mn_13_7 - ub_q3 >= G_CERT and mx_13_7 + ub_q3 <= 1
    print(f"  [1D-iv PASS] Complete multi-infinite proof (ALL q>=2, ALL u_i>=1 to inf):")
    print(f"               q=2,(1,1): Z_w={float(z_q2_11):.6f}; q=2,max(u)>=2: [{float(mn_13_7-ub_q2_u2):.5f},{float(mx_13_7+ub_q2_u2):.5f}]; q>=3: [{float(mn_13_7-ub_q3):.5f},{float(mx_13_7+ub_q3):.5f}]")

    # 1D(v) COMPLETE CLOSURE OF ALL 5 REMAINING MULTIVARIATE SELF-EXCLUSION REGIMES IN EXACT Fraction [CRITICAL-1 FIX]!
    # Every squarefree composite n <= sqrt(N) has budget <= 1/2, hence V_all(n) <= K_max(1/2) = 57.26960!
    K_max_half = dp_all[B_unit // 2 - 1]
    assert K_max_half == Fraction(572696, 10000) and K_max_half <= Fraction(5727, 100)
    # Exact Fraction Bernstein bounds on P([2, K_max_half]) and P([3, K_max_half]):
    b_2_h = poly_to_bernstein_exact(c_P, Fraction(2), K_max_half)
    ok_2h, mn_2h, mx_2h = bernstein_bisect_cert(b_2_h, Fraction(392, 1000), Fraction(674, 1000), max_depth=14)
    assert ok_2h
    margin_2 = min(mn_2h - G_CERT, Fraction(1) - mx_2h)
    b_3_h = poly_to_bernstein_exact(c_P, Fraction(3), K_max_half)
    ok_3h, mn_3h, mx_3h = bernstein_bisect_cert(b_3_h, Fraction(418, 1000), Fraction(674, 1000), max_depth=14)
    assert ok_3h
    margin_3 = min(mn_3h - G_CERT, Fraction(1) - mx_3h)

    def egf_fin_sh_ub(S_set: list[int], deg_max: int) -> list[Fraction]:
        if not S_set:
            return [Fraction(1)] + [Fraction(0)] * deg_max
        egf = [Fraction(1)] + [Fraction(0)] * deg_max
        for j in S_set:
            fac = [Fraction(0)] * (deg_max + 1)
            fact = 1
            for aj in range(1, deg_max + 1):
                fact *= aj
                fac[aj] = M_fin_sh_ub[(j, aj)] / fact
            negf = [Fraction(0)] * (deg_max + 1)
            for p1 in range(deg_max + 1):
                if egf[p1] == 0:
                    continue
                for aj in range(1, deg_max + 1 - p1):
                    negf[p1 + aj] += egf[p1] * fac[aj]
            egf = negf
        out = [Fraction(0)] * (deg_max + 1)
        fact = 1
        for a in range(1, deg_max + 1):
            fact *= a
            out[a] = fact * egf[a]
        return out

    # Precompute exact Fraction shifted-center EGF bounds for all 128 subsets of L_0..L_6 (g_j = psi_j - 3, V_fin = 3r + sum g_j):
    fin_sh_ub_by_mask = [egf_fin_sh_ub([j for j in range(L_FIN) if (mask >> j) & 1], DV_MAX) for mask in range(1 << L_FIN)]

    # (a) kk = 0: ALL 4 omitted regimes using the 100% EXACT shifted-center Taylor identity at c = 3!
    #   - q = 0: V_fin = 3r + sum g_j => P(V_fin) = sum_a d0(3r, a) (sum g_j)^a (TRUE q=0 expansion, NO V=7 bug!)
    #   - q >= 1: V_fin + V_inf = (3r + 7) + sum g_j - 7*Pi => trinomial expansion in (sum g_j)^a * Pi^b (b >= 1)
    #   - q = 1, v1 = 1: P(V_fin + 1) - P(V_fin) = sum_a (d0(3r+1, a) - d0(3r, a)) (sum g_j)^a
    max_mf_ub = Fraction(0)
    max_fi_q2_ub = Fraction(0)
    max_fi_q1v2_ub = Fraction(0)
    max_fi_r2v1_ub = Fraction(0)
    max_fi_r1v1_ub = Fraction(0)
    for mask in range(1, 1 << L_FIN):
        r = mask.bit_count()
        fub = fin_sh_ub_by_mask[mask]
        c0 = r * SHIFT_C
        c1 = c0 + M_INF
        if r >= 2:
            d0_r = [sum(c_P[p] * math.comb(p, a) * (c0 ** (p - a)) for p in range(a, DV_MAX + 1)) for a in range(DV_MAX + 1)]
            ub_mf = sum(abs(d0_r[a]) * fub[a] for a in range(r, DV_MAX + 1))
            max_mf_ub = max(max_mf_ub, ub_mf)
        d_s1_r = [sum(c_P[p] * math.comb(p, a) * (((c0 + 1) ** (p - a)) - (c0 ** (p - a))) for p in range(a + 1, DV_MAX + 1)) for a in range(DV_MAX + 1)]
        ub_v1 = sum(abs(d_s1_r[a]) * fub[a] for a in range(r, DV_MAX))
        if r >= 2:
            max_fi_r2v1_ub = max(max_fi_r2v1_ub, ub_v1)
        else:
            max_fi_r1v1_ub = max(max_fi_r1v1_ub, ub_v1)
        ub_q2 = Fraction(0)
        ub_q1v2 = Fraction(0)
        for a in range(r, DV_MAX + 1):
            for b in range(1, DV_MAX + 1 - a):
                cab = sum(c_P[p] * math.comb(p, a) * math.comb(p - a, b) * (c1 ** (p - a - b)) * ((-M_INF) ** b) for p in range(a + b, DV_MAX + 1))
                ub_q2 += abs(cab) * fub[a] * (rho_exact[b] ** 2)
                ub_q1v2 += abs(cab) * fub[a] * rho2_ub[b]
        max_fi_q2_ub = max(max_fi_q2_ub, ub_q2)
        max_fi_q1v2_ub = max(max_fi_q1v2_ub, ub_q1v2)
    assert max_mf_ub < margin_2
    assert max_fi_q2_ub < margin_2
    assert max_fi_q1v2_ub < margin_2
    assert max_fi_r2v1_ub < margin_3
    assert max_fi_r1v1_ub < margin_2  # Even r=1, q=1, v1=1 ALSO closes analytically in 1 shot, reinforcing the 1,152 exact checks!

    # (b) ALL 54 nonzero active top tuples kk != 0 x ALL 128 finite subsets x ALL q >= 0 infinite bands (|S|+q >= 1)!
    active_kks = []

    def enum_kk(idx: int, rem: Fraction, kk: list[int]):
        if idx == NB:
            if any(kk):
                active_kks.append(tuple(kk))
            return
        a_hi = BANDS[idx][2]
        for kv in range(int(rem / a_hi) + 1):
            enum_kk(idx + 1, rem - kv * a_hi, kk + [kv])

    enum_kk(0, Fraction(1, 2) - Fraction(1, D0), [])
    assert len(active_kks) == 54
    max_kk_ub = Fraction(0)
    min_kk_slack = Fraction(99)
    for kk in active_kks:
        H_c = [Fraction(0)] * (DV_MAX + 1)
        for idx, m in enumerate(MONS):
            wi = w_cert[idx]
            if wi == 0 or m == "SHARP_23" or m[0] == 0:
                continue
            prod = wi
            for i in range(NB):
                mi, ki = m[i + 1], kk[i]
                if mi == 0:
                    if ki > 0:
                        prod = Fraction(0)
                        break
                else:
                    if ki == 0 or ki > mi:
                        prod = Fraction(0)
                        break
                    prod *= chs_diff[i][ki][mi]
            if prod != 0:
                for p, cp in enumerate(phi_V_poly[m[0]]):
                    H_c[p] += prod * cp
        if all(c == 0 for c in H_c):
            continue
        deg = max(p for p in range(1, DV_MAX + 1) if H_c[p] != 0)
        worst_ub_kk = Fraction(0)
        for mask in range(1 << L_FIN):
            r = mask.bit_count()
            if r > deg:
                continue
            fub = fin_sh_ub_by_mask[mask]
            c0 = r * SHIFT_C
            c1 = c0 + M_INF
            # TRUE q = 0 (requires r >= 1): H(3r + sum g_j)
            if r >= 1:
                d0_k = [sum(H_c[p] * math.comb(p, a) * (c0 ** (p - a)) for p in range(a, deg + 1)) for a in range(deg + 1)]
                ub0 = sum(abs(d0_k[a]) * fub[a] for a in range(r, deg + 1))
                if ub0 > worst_ub_kk:
                    worst_ub_kk = ub0
            # TRUE q >= 1 (dominated by q = 1 since rho_b < 1!): H(3r + 7 + sum g_j - 7*Pi)
            ub1 = Fraction(0)
            for a in range(r, deg + 1):
                if fub[a] == 0:
                    continue
                for b in range(1, deg + 1 - a):
                    cab = sum(H_c[p] * math.comb(p, a) * math.comb(p - a, b) * (c1 ** (p - a - b)) * ((-M_INF) ** b) for p in range(a + b, deg + 1))
                    ub1 += abs(cab) * fub[a] * rho_exact[b]
            if ub1 > worst_ub_kk:
                worst_ub_kk = ub1
        max_kk_ub = max(max_kk_ub, worst_ub_kk)
        # Exact Fraction Bernstein certification of Z_full(V, kk) on [1, K_max_kk] with EXACT required margin worst_ub_kk!
        rem_kk = Fraction(1, 2) - sum(kk[i] * BANDS[i][1] for i in range(NB))
        B_lim_kk = int(rem_kk * B_unit)
        if Fraction(B_lim_kk, B_unit) >= rem_kk:
            B_lim_kk -= 1
        K_max_kk = dp_all[B_lim_kk] if B_lim_kk > 0 else M_INF
        e23_kk = sum(kk[i] for i in B2_IDXS) * kk[B3_IDX]
        Z_c_kk = poly_V_for_state(list(kk), e23_kk)
        ok_kk, mn_kk, mx_kk = bernstein_cert_2piece(Z_c_kk, K_max_kk, G_CERT + worst_ub_kk, Fraction(1) - worst_ub_kk, max_depth=14)
        assert ok_kk, f"Mixed Top x Small Bernstein FAIL at kk={kk}!"
        slack_kk = min(mn_kk - G_CERT - worst_ub_kk, Fraction(1) - mx_kk - worst_ub_kk)
        min_kk_slack = min(min_kk_slack, slack_kk)
    print(f"  [1D-v PASS] ALL 5 OMITTED MULTIVARIATE SE REGIMES CERTIFIED IN EXACT Fraction (shifted center c={SHIFT_C}, K_max(1/2)={float(K_max_half):.5f}):")
    print(f"              P([2,K_h]) margin={float(margin_2):.6f}, P([3,K_h]) margin={float(margin_3):.6f}")
    print(f"              Multi-Fin(r>=2,q=0): UB={float(max_mf_ub):.6f} < {float(margin_2):.6f}; Fin x Multi-Inf(q>=2): UB={float(max_fi_q2_ub):.6f} < {float(margin_2):.6f}")
    print(f"              Fin x Single-Inf: v1>=2 UB={float(max_fi_q1v2_ub):.6f} < {float(margin_2):.6f}; r>=2,v1=1 UB={float(max_fi_r2v1_ub):.6f} < {float(margin_3):.6f}; r=1,v1=1 UB={float(max_fi_r1v1_ub):.6f} < {float(margin_2):.6f}")
    print(f"              ALL 54 nonzero kk x 128 Fin subsets x ALL q>=0: max UB={float(max_kk_ub):.6f}, exact Bernstein min slack=+{float(min_kk_slack):.6f} > 0 ({time.time()-t_se:.2f}s)!")

    # 1E. Exhaustive Direct Real-Integer Divisor-Sum Checks: EXACT Fraction on small N [MINOR-2 FIX] + fast up to N=100,000!
    print("  [1E-exact] Pure EXACT Fraction real-integer direct divisor sums (ZERO floats!) for N in {5, 10, 31, 100, 121, 169, 232}:")
    for N_ex in (5, 10, 31, 100, 121, 169, 232):
        S_ex = math.isqrt(N_ex)
        spf_ex = sieve_spf(N_ex)
        is_sqf_ex = [1] * (S_ex + 1)
        mu_ex = [1] * (S_ex + 1)
        for p in range(2, S_ex + 1):
            if spf_ex[p] == p:
                for m in range(p, S_ex + 1, p):
                    mu_ex[m] = -mu_ex[m]
                for m in range(p * p, S_ex + 1, p * p):
                    is_sqf_ex[m] = 0
                    mu_ex[m] = 0
        # For N <= 232, 2^24 > N so every prime p <= sqrt(N) lies in TOP or E2 (pure exact Fraction!)
        p_b_ex = {p: classify_prime_exact(p, N_ex) for p in range(2, S_ex + 1) if spf_ex[p] == p}
        Zf_ex = [Fraction(0)] * (S_ex + 1)
        b2_s = set(B2_IDXS)
        for d in range(2, S_ex + 1):
            if not is_sqf_ex[d]:
                continue
            ps, x = [], d
            while x > 1:
                p = spf_ex[x]
                ps.append(p)
                x //= p
            mE, ss, p2s, p3s = 0, [0] * NB, [], []
            for p in ps:
                knd, idx_b = p_b_ex[p]
                assert knd in ("E2", "TOP")
                if knd == "E2":
                    mE += 1
                else:
                    ss[idx_b] += 1
                    if idx_b in b2_s:
                        p2s.append(p)
                    elif idx_b == B3_IDX:
                        p3s.append(p)
            e23_d = sum(1 for a in p2s for b in p3s if a * b <= S_ex)
            Zf_ex[d] = mE * G_CERT + Z_full_exact(Fraction(0), ss, e23_d)
        w_ex_tab = [Fraction(0)] * (S_ex + 1)
        for u in range(2, S_ex + 1):
            if is_sqf_ex[u]:
                zu = Zf_ex[u]
                for d in range(u, S_ex + 1, u):
                    if is_sqf_ex[d]:
                        w_ex_tab[d] += mu_ex[d // u] * zu
        Zw_ex = [Fraction(0)] * N_ex
        Zw_ex[1] = Fraction(1)
        for d in range(2, S_ex + 1):
            wd = w_ex_tab[d]
            if wd != 0:
                for n in range(2 * d, N_ex, d):
                    Zw_ex[n] += wd
        mn_ex, mx_ex = Fraction(99), Fraction(-99)
        for n in range(2, N_ex):
            if spf_ex[n] == n:
                assert Zw_ex[n] == 0
            else:
                assert G_CERT <= Zw_ex[n] <= 1
                mn_ex = min(mn_ex, Zw_ex[n])
                mx_ex = max(mx_ex, Zw_ex[n])
        print(f"             N={N_ex:3d}: [EXACT Fraction PASS] Z_w(comp) in [{float(mn_ex):.6f}, {float(mx_ex):.6f}] (min >= 158/625 exact!)")

    w_cert_f = [float(x) for x in w_cert]
    chs_f = [[[float(v) for v in row] for row in band] for band in chs_exact]
    gf = float(G_CERT)
    real_stats = {}
    print("  [1E] Exhaustive real-integer direct divisor sums (ALL 2 <= n < N):")
    for N_test in (5, 10, 31, 232, 1000, 10000, 100000):
        tn = time.time()
        spf = sieve_spf(N_test)
        Zw, w_tab = build_certified_Zw_and_w(N_test, w_cert_f, chs_f, layers_meta)
        S = math.isqrt(N_test)
        mn_c, mx_c, arg_mn, arg_mx = 99.0, -99.0, -1, -1
        for n in range(2, N_test):
            if spf[n] == n:
                assert Zw[n] == 0.0, f"Prime {n} nonzero!"
            else:
                v = Zw[n]
                if v < mn_c:
                    mn_c, arg_mn = v, n
                if v > mx_c:
                    mx_c, arg_mx = v, n
        assert mn_c >= gf - 1e-9 and mx_c <= 1.0 + 1e-9
        div_norm = sum(abs(w_tab[d]) / d for d in range(2, S + 1))
        l1_norm = sum(abs(w_tab[d]) for d in range(2, S + 1))
        real_stats[N_test] = (mn_c, mx_c, arg_mn, arg_mx, div_norm, l1_norm)
        print(f"       N={N_test:6d}: [PASS] Z_w(comp) in [{mn_c:.6f} (n={arg_mn}), {mx_c:.6f} (n={arg_mx})], ||w||_div={div_norm:.4f}, ||w||_1={l1_norm:.2f} ({time.time()-tn:.2f}s)")

    # 1F. Direct Deterministic Proth-Certified Large-N Mobius-Lattice Divisor-Sum Checks (N = 2^2400 & N = 2^12000!)
    def eval_Z_full_large(primes_list: list[int], N_big: int, S_big: int) -> float:
        if not primes_list:
            return 0.0
        mE, ss = 0, [0] * NB
        fin_cnt: dict[int, int] = {}
        inf_cnt: dict[int, int] = {}
        p2s, p3s = [], []
        b2_set = set(B2_IDXS)
        for p in primes_list:
            knd, idx_b = classify_prime_exact(p, N_big)
            if knd == "E2":
                mE += 1
            elif knd == "TOP":
                ss[idx_b] += 1
                if idx_b in b2_set:
                    p2s.append(p)
                elif idx_b == B3_IDX:
                    p3s.append(p)
            elif knd == "FIN":
                fin_cnt[idx_b] = fin_cnt.get(idx_b, 0) + 1
            else:
                inf_cnt[idx_b] = inf_cnt.get(idx_b, 0) + 1
        e23 = sum(1 for a in p2s for b in p3s if a * b <= S_big)

        def psif(r: int, K: int, s: int) -> float:
            if s == 0:
                return 0.0
            if r == 1:
                return float(s)
            x0 = (K + 1.0) / (K - 1.0)
            u = (K + 1.0 - 2.0 * s) / (K - 1.0)
            return (math.cosh(r * math.acosh(x0)) - math.cos(r * math.acos(max(-1.0, min(1.0, u))))) / (math.cosh(r * math.acosh(x0)) - 1.0)

        V = sum(psif(layers_meta[j][1], layers_meta[j][0], c) for j, c in fin_cnt.items())
        if inf_cnt:
            pr = 1.0
            for mi, uc in inf_cnt.items():
                Dm = D0 * (2 ** L_FIN)
                for st in range(mi):
                    rm = Dm // (2 * D0 * (2 ** st))
                    Dm = (25 * rm * rm) // 4
                rm = Dm // (2 * D0 * (2 ** mi))
                Km = (25 * rm * rm) // 4 - 1
                pr *= (1.0 - psif(rm, Km, uc) / float(M_INF))
            V += float(M_INF) * (1.0 - pr)
        chV = [0.0] * (DV_MAX + 1) if V == 0.0 else [1.0]
        if V > 0.0:
            u = 1.0 - 2.0 * V / float(K0)
            tp, tc = 1.0, u
            chV.append(tc - 1.0)
            for _ in range(2, DV_MAX + 1):
                tp, tc = tc, 2.0 * u * tc - tp
                chV.append(tc - 1.0)
        val = mE * gf
        for idx_m, m in enumerate(MONS):
            wm = w_cert_f[idx_m]
            if wm == 0.0:
                continue
            if m == "SHARP_23":
                val += wm * e23
            else:
                v = chV[m[0]] if m[0] > 0 else 1.0
                if v == 0.0:
                    continue
                for i in range(NB):
                    mi_v = m[i + 1]
                    if mi_v > 0:
                        v *= chs_f[i][ss[i]][mi_v]
                        if v == 0.0:
                            break
                val += wm * v
        return val

    def direct_mobius_Zw(ps: list[int], N_big: int, S_big: int) -> float:
        """Compute EXACT Z_w(prod ps) directly from strict-proper-divisor Mobius lattice (<= S_big)!"""
        k = len(ps)
        prod_all = 1
        for p in ps:
            prod_all *= p
        assert 2 <= prod_all < N_big
        # Compute Z_full(d) on all subsets d | prod_all with 1 < d <= S_big
        sub_prods = [1] * (1 << k)
        for mask in range(1, 1 << k):
            lsb = mask & -mask
            bit = lsb.bit_length() - 1
            sub_prods[mask] = sub_prods[mask ^ lsb] * ps[bit]
        Zf_sub = [0.0] * (1 << k)
        for mask in range(1, 1 << k):
            if sub_prods[mask] <= S_big:
                plist = [ps[i] for i in range(k) if (mask >> i) & 1]
                Zf_sub[mask] = eval_Z_full_large(plist, N_big, S_big)
        # Mobius inversion over subset lattice for w(d) on d <= S_big, sum over strict proper divisors (mask != full)
        w_sub = Zf_sub[:]
        for i in range(k):
            for mask in range(1 << k):
                if (mask >> i) & 1:
                    w_sub[mask] -= w_sub[mask ^ (1 << i)]
        full = (1 << k) - 1
        return sum(w_sub[m] for m in range(1, full) if sub_prods[m] <= S_big)

    # N1 = 2^2400: deterministic Proth primes in ALL 10 top+E2 bands + L_0..L_6!
    N1 = 1 << 2400
    S1 = 1 << 1200
    proth_N1_specs = [
        ("B0",  73786976294838206549, 69),
        ("B1a", 162259276829213363391578010288257, 111),
        ("B1b", 46768052394588893382517914646921056628989841375495, 168),
        ("B2a", 13479973333575319897333507543509815336818572211270286240551805125865, 227),
        ("B2b", 15177100720513508366558296147058741458143803430094840009779784451085189728165691869, 277),
        ("B3",  573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421639427, 352),
        ("E1a", 21661481985318866090456360813617841433097164651373566993519371723551728967231450179999800047688590453885868835635965404913860677, 427),
        ("E1b", 24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728957351, 477),
        ("E1c", 27459190640522438859927603196325572869077741200573221637577853836742172733590624208490238562645818219909185245565923432148487951998866575250296113164460232379, 527),
        ("E2",  30916300184138066757562815127455898754391418637651479989257882011612153138316483396289550132655380623699708928252017417418920629288343901245943269387736645989575846518587995, 577),
        ("L0",  68719476911, 39),
        ("L1",  131113, 20),
        ("L2",  161, 11),
        ("L3",  19, 6),
        ("L4",  1, 4),
    ]
    p1: dict[str, int] = {"L5": 3, "L6": 2}
    for nm, k_p, e_p in proth_N1_specs:
        pv = k_p * (1 << e_p) + 1
        verify_proth(pv, k_p, e_p, 3)
        p1[nm] = pv
    # Verify exact band placement of EVERY prime at N1 = 2^2400!
    assert classify_prime_exact(p1["E2"], N1) == ("E2", 0)
    for i, (nm, _, _) in enumerate(BANDS):
        assert classify_prime_exact(p1[nm], N1) == ("TOP", i)
    for j in range(L_FIN):
        assert classify_prime_exact(p1[f"L{j}"], N1) == ("FIN", j)
    n1_cases = [
        ("B2a*B3 (SHARP_23 SE <= sqrt N)", [p1["B2a"], p1["B3"]]),
        ("B2b*B3 (> sqrt N)", [p1["B2b"], p1["B3"]]),
        ("B0*B1a*B1b*L0*L1*L2*L3*L4*L5*L6 (10-band SE <= sqrt N)", [p1["B0"], p1["B1a"], p1["B1b"], p1["L0"], p1["L1"], p1["L2"], p1["L3"], p1["L4"], p1["L5"], p1["L6"]]),
        ("E1c*E2*L0*L1*L5*L6 (edge+fin > sqrt N)", [p1["E1c"], p1["E2"], p1["L0"], p1["L1"], p1["L5"], p1["L6"]]),
        ("E2*B2a*B3 (> sqrt N)", [p1["E2"], p1["B2a"], p1["B3"]]),
        ("B1b*B2a*B2b*B3 (> sqrt N)", [p1["B1b"], p1["B2a"], p1["B2b"], p1["B3"]]),
        ("L0*L1*L2*L3*L4*L5*L6 (ALL 7 fin layers SE <= sqrt N)", [p1["L0"], p1["L1"], p1["L2"], p1["L3"], p1["L4"], p1["L5"], p1["L6"]]),
    ]
    n1_vals = []
    for lbl, plist in n1_cases:
        zv = direct_mobius_Zw(plist, N1, S1)
        assert gf - 1e-9 <= zv <= 1.0 + 1e-9, f"N1 FAIL {lbl}: {zv}"
        n1_vals.append((lbl, zv))

    # N2 = 2^12000: deterministic Proth primes in L_0..L_6 + 6 primes (2,3,5,7,11,13) in B_0^inf!
    N2 = 1 << 12000
    S2 = 1 << 6000
    proth_N2_specs = [
        ("L4", 1103, 13),
        ("L3", 2097215, 25),
        ("L2", 35184372088855, 48),
        ("L1", 4951760157141521099596497035, 95),
        ("L0", 98079714615416886934934209737619787751599303819750540033, 189),
    ]
    p2: dict[str, int] = {"L6": 17, "L5": 227}
    for nm, k_p, e_p in proth_N2_specs:
        pv = k_p * (1 << e_p) + 1
        verify_proth(pv, k_p, e_p, 3)
        p2[nm] = pv
    for j in range(L_FIN):
        assert classify_prime_exact(p2[f"L{j}"], N2) == ("FIN", j)
    inf_primes = [2, 3, 5, 7, 11, 13]
    for q in inf_primes:
        assert classify_prime_exact(q, N2) == ("INF", 0)
    n2_cases = [
        ("B0^inf 2-prime SE (2*3=6)", [2, 3]),
        ("B0^inf 6-prime SE (2*3*5*7*11*13=30030)", inf_primes),
        ("B0^inf(3) x L6 x L5 x L4 x L3 SE", [2, 3, 5, p2["L6"], p2["L5"], p2["L4"], p2["L3"]]),
        ("B0^inf(3) x ALL 7 fin layers L0..L6 SE (10 primes)", [2, 3, 5, p2["L0"], p2["L1"], p2["L2"], p2["L3"], p2["L4"], p2["L5"], p2["L6"]]),
    ]
    n2_vals = []
    for lbl, plist in n2_cases:
        zv = direct_mobius_Zw(plist, N2, S2)
        assert gf - 1e-9 <= zv <= 1.0 + 1e-9, f"N2 FAIL {lbl}: {zv}"
        n2_vals.append((lbl, zv))
    print(f"  [1F PASS] Proth-certified large-N direct Mobius-lattice checks:")
    for lbl, zv in n1_vals:
        print(f"            N=2^2400  | {lbl:54s}: Z_w = {zv:.6f}")
    for lbl, zv in n2_vals:
        print(f"            N=2^12000 | {lbl:54s}: Z_w = {zv:.6f}")
    print(f"  >>> SUITE 1 COMPLETE PASS ({time.time()-t0:.2f}s) <<<\n")
    return real_stats


# =============================================================================
# SUITE 2 (OBJECTIVE N2.1): EXACT 3/10 ASYMPTOTIC CEILING REFUTING 1/3
# =============================================================================
def run_suite_2():
    t0 = time.time()
    print("=" * 84)
    print("SUITE 2 (OBJECTIVE N2.1): REFUTATION OF 1/3 CEILING (limsup g*(N) <= 3/10)")
    print("=" * 84)

    # 2A. Exact symbolic Farkas dual cancellation identity for ALL M = 3..40 (incl. non-squarefree immunity)
    for M in range(3, 41):
        u_quad = Fraction(3, math.comb(M, 2))
        u_rPi = Fraction(12, M)
        l_q2 = Fraction(3) * (1 - Fraction(2, M))
        l_p2 = Fraction(3, M)
        l_tri = Fraction(1, math.comb(M, 3))
        l_qPi = Fraction(6, M)
        sum_u = math.comb(M, 2) * u_quad + u_rPi
        sum_l = 2 * l_q2 + M * l_p2 + math.comb(M, 3) * l_tri + 2 * l_qPi
        assert sum_u == 3 + Fraction(12, M) and sum_l == 10
        # Exact cancellation on EVERY divisor class:
        assert math.comb(M, 2) * u_quad - (l_q2 + l_qPi) == 0                             # d = q_alpha
        assert (M - 1) * u_quad + u_rPi - (l_p2 + math.comb(M - 1, 2) * l_tri + 2 * l_qPi) == 0  # d = p_i
        assert (M - 1) * u_quad - l_qPi == 0                                             # d = q_alpha * p_i
        assert u_quad + u_rPi - ((M - 2) * l_tri + 2 * l_qPi) == 0                       # d = p_i * p_j
        assert u_rPi - 2 * l_qPi == 0                                                    # d | Pi, omega(d) >= 3
        assert sum_u / sum_l == Fraction(3, 10) + Fraction(6, 5 * M)
    print("  [2A PASS] Exact Fraction Farkas dual identity verified for ALL M = 3..40 (0 residual on ALL divisor classes, non-squarefree immune)!")

    # 2B. Explicit 140-digit Proth-certified witness N* = 4 * Pi_37^2 breaking 1/3 (g*(N*) <= 123/370 < 1/3)
    spf = sieve_spf(250)
    ps = [p for p in range(13, 182) if spf[p] == p]
    assert len(ps) == 37 and ps[0] == 13 and ps[1] == 17 and ps[-1] == 181 and ps[0] * ps[1] > ps[-1]
    Pi = 1
    for p in ps:
        Pi *= p
    S = 2 * Pi
    N_star = S * S
    k1 = 509045407805020768048453078314725
    k2 = 509045407805020768048453078314869
    kr = 14062379390613698717338516288443547
    q1 = k1 * (1 << 115) + 1
    q2 = k2 * (1 << 115) + 1
    r = kr * (1 << 118) + 1
    verify_proth(q1, k1, 115, 3)
    verify_proth(q2, k2, 115, 3)
    verify_proth(r, kr, 118, 3)
    assert ps[-1] < q1 < q2 < S < r < N_star
    assert q1 * q2 * ps[-2] * ps[-1] < N_star  # (H1)
    assert q2 * ps[-1] <= S                    # (H2)
    assert q1 * ps[0] * ps[1] > S              # (H3)
    assert r * Pi < N_star                     # (H4)
    assert q1 * q2 > S                         # (H5)
    bd_37 = Fraction(3, 10) + Fraction(6, 5 * 37)
    assert bd_37 == Fraction(123, 370) < Fraction(1, 3)
    print(f"  [2B PASS] 140-digit Proth witness N* = 4*Pi_37^2 ({len(str(N_star))} digits): q1, q2, r certified (base a=3),")
    print(f"            (H1)-(H5) exact int verified => g*(N*) <= {bd_37} = {float(bd_37):.10f} < 1/3!")

    # 2C. Pure-Bertrand all-N >= (3 * Pi'_37)^2 check (ZERO PNT!) + M >= 4 boundary check [MODERATE-2 FIX]
    ps_b = [p for p in range(29, 250) if spf[p] == p][:37]
    assert len(ps_b) == 37 and ps_b[0] == 29 and ps_b[1] == 31 and ps_b[-1] == 199
    assert ps_b[0] * ps_b[1] == 899 > 796 == 4 * ps_b[-1]
    Pi_b = 1
    for p in ps_b:
        Pi_b *= p
    N_bert = (3 * Pi_b) ** 2
    assert 3 * Pi_b > (ps_b[0] * ps_b[1]) ** 2
    # Also verify M = 4 minimum threshold for Cor. N2.1B Part 2 (M >= 4 guarantees Pi_M >= p1*p2*p3*p4 > (p1*p2)^2 => H5 holds!):
    ps_4 = [11, 13, 17, 19]
    assert ps_4[0] * ps_4[1] > 4 * ps_4[-1] and (ps_4[0] * ps_4[1] * ps_4[2] * ps_4[3]) > (ps_4[0] * ps_4[1]) ** 2
    print(f"  [2C PASS] Pure-Bertrand all-N >= (3*Pi'_37)^2 ({len(str(N_bert))} digits): P'=[29..199], p1*p2=899 > 4*p37=796 => g*(N) <= 123/370 < 1/3! (And M>=4 H5 verified!)")

    # 2D. Exact pure-rational infinite-T Master LP sharpness witness F*(t) hitting 3/10 for ALL t >= 1 to infinity!
    terms = [
        (Fraction(-5, 4), Fraction(2, 3)),
        (Fraction(302, 45), Fraction(1, 2)),
        (Fraction(-875, 108), Fraction(2, 5)),
        (Fraction(7, 10), Fraction(1, 3)),
        (Fraction(208, 135), Fraction(1, 4)),
    ]

    def F_star(t: int) -> Fraction:
        return Fraction(2, 5) + sum(c * (r_i ** t) for c, r_i in terms)

    def w_star(t: int) -> Fraction:
        return sum(c * ((r_i - 1) ** t) for c, r_i in terms)

    assert F_star(0) == 0 and F_star(1) == Fraction(3, 10) and F_star(2) == Fraction(2, 5) and F_star(3) == Fraction(2, 5)
    f_lo, f_hi, se_lo, se_hi = Fraction(99), Fraction(-99), Fraction(99), Fraction(-99)
    for t in range(1, 41):
        ft = F_star(t)
        assert Fraction(3, 10) <= ft <= Fraction(2, 5)
        f_lo, f_hi = min(f_lo, ft), max(f_hi, ft)
        if t >= 2:
            se = ft - w_star(t)
            assert Fraction(3, 10) <= se <= Fraction(3, 5)
            se_lo, se_hi = min(se_lo, se), max(se_hi, se)
    # Exact geometric tail dominance for ALL t >= 41 to infinity:
    ratio_tail = sum(abs(c) * ((r_i / Fraction(2, 3)) ** 41) for c, r_i in terms[1:])
    assert ratio_tail < Fraction(5, 4)  # guarantees F*(t) < 2/5 strictly for ALL t >= 41!
    f_err_41 = sum(abs(c) * (r_i ** 41) for c, r_i in terms)
    w_err_41 = sum(abs(c) * ((1 - r_i) ** 41) for c, r_i in terms)
    assert f_err_41 < Fraction(1, 10**7) and w_err_41 < Fraction(2, 10**5)
    print(f"  [2D PASS] Exact infinite-T Master LP witness F*(t) (t=1..40 exact + t>=41 tail):")
    print(f"            F* in [{f_lo}, {f_hi}], SE in [{se_lo}, {se_hi}], t>=41 |F*-2/5|<={float(f_err_41):.2e}, |w*|<={float(w_err_41):.2e}!")
    print(f"  >>> SUITE 2 COMPLETE PASS ({time.time()-t0:.2f}s) <<<\n")


# =============================================================================
# SUITE 3 (OBJECTIVE N2.2): DIVISOR-NORM & l^1 PHASE TRANSITION MAP
# =============================================================================
def run_suite_3(real_stats: dict):
    t0 = time.time()
    print("=" * 84)
    print("SUITE 3 (OBJECTIVE N2.2): DIVISOR-NORM & l^1 PHASE TRANSITION MAP")
    print("=" * 84)
    # 3A. Double-exponential D_m growth and explicit C_div <= 34 constant (||w||_div = L^{o(1)})
    Dm = D0 * (2 ** L_FIN)
    log_gaps = []
    for m in range(6):
        rm = Dm // (2 * D0 * (2 ** m))
        D_next = (25 * rm * rm) // 4
        log_gaps.append(math.log(D_next / Dm))
        Dm = D_next
    # Check exact worst-case Erdos/Cauchy-Schwarz sum sqrt(S_m) <= sqrt(4 + 2*sqrt(2))*sqrt(log L) [MINOR-3 FIX]
    c_div_tight = 2.01 * DV_MAX * float(C_INF) * math.sqrt(4.0 + 2.0 * math.sqrt(2.0))
    c_div_val = 2.01 * DV_MAX * float(C_INF) * (math.sqrt(2.0) / (math.sqrt(2.0) - 1.0))
    assert c_div_tight < 26.0 and c_div_val < 34.0
    print(f"  [3A PASS] Double-exponential log(D_{{m+1}}/D_m) = {[round(x, 2) for x in log_gaps]}")
    print(f"            Explicit subpolynomial constant: tight={c_div_tight:.4f} < conservative={c_div_val:.4f} < 34 => ||w||_div <= exp(34*sqrt(log L) + O(log log L)) = L^{{o(1)}}!")

    # 3B. Unconditional prime-square Mertens lower bounds verified against actual certified Z_w
    gf = float(G_CERT)
    for N_test in (232, 1000, 10000, 100000):
        S = math.isqrt(N_test)
        spf = sieve_spf(S)
        ps_lt = [p for p in range(2, S + 1) if spf[p] == p and p * p < N_test]
        lb_div = gf * sum(1.0 / p for p in ps_lt)
        lb_l1 = gf * len(ps_lt)
        _, _, _, _, dnorm, l1norm = real_stats[N_test]
        assert dnorm >= lb_div - 1e-9 and l1norm >= lb_l1 - 1e-9
        print(f"  [3B PASS] N={N_test:6d}: ||w||_div={dnorm:.4f} >= g*sum(1/p)={lb_div:.4f}; ||w||_1={l1norm:.2f} >= g*pi(sqrt(N)-1)={lb_l1:.2f}")
    print(f"  >>> SUITE 3 COMPLETE PASS ({time.time()-t0:.2f}s) <<<\n")


# =============================================================================
# SUITE 4 (OBJECTIVE N3): SPECTRAL, FILTER & PARITY-BARRIER CONSEQUENCES (SV-93)
# =============================================================================
def agm(a: float, b: float) -> float:
    for _ in range(40):
        a, b = 0.5 * (a + b), math.sqrt(a * b)
        if abs(a - b) < 1e-15:
            break
    return a


def zolotarev_asym_rate(delta: float, a: float) -> float:
    km = math.sqrt(delta * (1.0 - a) / (a * (1.0 - delta)))
    kmp = math.sqrt(1.0 - km * km)
    K_km = math.pi / (2.0 * agm(1.0, kmp))
    Kp_km = math.pi / (2.0 * agm(1.0, km))
    return math.pi * Kp_km / K_km


def phi_star(n: int) -> int:
    res, x, p = 1, n, 2
    while p * p <= x:
        if x % p == 0:
            k = 0
            while x % p == 0:
                x //= p
                k += 1
            res *= (p - 2) if k == 1 else (p ** (k - 2)) * (p - 1) ** 2
        p += 1
    if x > 1:
        res *= x - 2
    return res


def build_H_projector(N: int, Q: int) -> list[list[float]]:
    dim = N - 1
    H = [[1.0 if i == j else 0.0 for j in range(dim)] for i in range(dim)]
    for a in range(1, N):
        if N % a != 0:
            continue
        M = N // a
        if M == 1:
            continue
        units = [u for u in range(1, M) if math.gcd(u, M) == 1]
        idx = [a * u - 1 for u in units]
        k = len(units)
        divs = [d for d in range(1, M + 1) if M % d == 0 and d <= Q]
        basis: list[list[float]] = []
        for d in divs:
            for r in range(d):
                if math.gcd(r, d) != 1:
                    continue
                v = [1.0 if (u % d == r) else 0.0 for u in units]
                for _ in range(2):
                    for b in basis:
                        dot = sum(x * y for x, y in zip(v, b))
                        for i in range(k):
                            v[i] -= dot * b[i]
                nrm = math.sqrt(sum(x * x for x in v))
                if nrm > 1e-9:
                    basis.append([x / nrm for x in v])
        assert len(basis) == sum(phi_star(d) for d in divs)
        for b in basis:
            for ip, ii in enumerate(idx):
                bi = b[ip]
                if bi == 0.0:
                    continue
                row = H[ii]
                for jp, jj in enumerate(idx):
                    row[jj] -= bi * b[jp]
    return H


def build_major_arc_matrix(N: int, Q_maj: int = 3, eta: float = 0.004) -> list[list[float]]:
    raw = []
    for q in range(1, Q_maj + 1):
        for a in range(q):
            if math.gcd(a, q) != 1:
                continue
            c = a / q
            if c > 0.5:
                c -= 1.0
            lo, hi = c - eta, c + eta
            if lo < -0.5:
                raw.append((-0.5, hi))
                raw.append((lo + 1.0, 0.5))
            elif hi > 0.5:
                raw.append((lo, 0.5))
                raw.append((-0.5, hi - 1.0))
            else:
                raw.append((lo, hi))
    raw.sort()
    ivs = [list(raw[0])]
    for a, b in raw[1:]:
        if a <= ivs[-1][1] + 1e-15:
            ivs[-1][1] = max(ivs[-1][1], b)
        else:
            ivs.append([a, b])
    meas = sum(b - a for a, b in ivs)
    dim = N - 1
    c_arr = [0.0] * dim
    c_arr[0] = meas
    for d in range(1, dim):
        twopid = 2.0 * math.pi * d
        c_arr[d] = sum((math.sin(twopid * b) - math.sin(twopid * a)) / twopid for a, b in ivs)
    return [[c_arr[abs(i - j)] for j in range(dim)] for i in range(dim)]


def jacobi_eig(A: list[list[float]], tol: float = 1e-11, max_sweeps: int = 40, need_vecs: bool = True) -> tuple[list[float], list[list[float]]]:
    n = len(A)
    M = [row[:] for row in A]
    VT = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)] if need_vecs else []
    inv_n2 = 0.2 / (n * n)
    tiny = tol * 0.1
    for sweep in range(max_sweeps):
        s_off, max_off = 0.0, 0.0
        for p in range(n - 1):
            rp = M[p]
            for q in range(p + 1, n):
                v = abs(rp[q])
                s_off += v
                if v > max_off:
                    max_off = v
        if max_off < tol or s_off < tol * n:
            break
        thresh = (s_off * inv_n2) if sweep < 3 else 0.0
        for p in range(n - 1):
            rp = M[p]
            for q in range(p + 1, n):
                apq = rp[q]
                if abs(apq) <= thresh or abs(apq) < tiny:
                    continue
                app = rp[p]
                rq = M[q]
                aqq = rq[q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                rp[p] = app - t * apq
                rq[q] = aqq + t * apq
                rp[q] = rq[p] = 0.0
                for k in range(p):
                    mkp, mkq = rp[k], rq[k]
                    rp[k] = M[k][p] = c * mkp - s * mkq
                    rq[k] = M[k][q] = s * mkp + c * mkq
                for k in range(p + 1, q):
                    mkp, mkq = rp[k], M[k][q]
                    rp[k] = M[k][p] = c * mkp - s * mkq
                    M[k][q] = rq[k] = s * mkp + c * mkq
                for k in range(q + 1, n):
                    mkp, mkq = rp[k], rq[k]
                    rp[k] = M[k][p] = c * mkp - s * mkq
                    rq[k] = M[k][q] = s * mkp + c * mkq
                if need_vecs:
                    vp, vq = VT[p], VT[q]
                    for k in range(n):
                        vpk, vqk = vp[k], vq[k]
                        vp[k] = c * vpk - s * vqk
                        vq[k] = s * vpk + c * vqk
    return [M[i][i] for i in range(n)], VT


def run_suite_4(w_cert, chs_exact, layers_meta):
    t0 = time.time()
    print("=" * 84)
    print("SUITE 4 (OBJECTIVE N3): SPECTRAL, FILTER & EXACT PARITY-BARRIER CONSEQUENCES")
    print("=" * 84)

    # 4A. Exact Fraction cosh(log 3) = 5/3 threshold & filter degree tables
    ratio_g = (1 + G_CERT) / (1 - G_CERT)
    assert ratio_g == Fraction(783, 467) > Fraction(5, 3)
    gf = float(G_CERT)
    gam_s = math.acosh(float(ratio_g))
    gam_p = math.acosh((1.0 + gf / 2.0) / (1.0 - gf / 2.0))
    assert gam_s > math.log(3.0)
    k_s6 = math.ceil(math.acosh(1e6) / gam_s)
    k_p6 = math.ceil(math.acosh(1e6) / gam_p)
    assert k_s6 == 14 and k_p6 == 20
    print(f"  [4A PASS] Exact Fraction (1+g_cert)/(1-g_cert) = {ratio_g} > 5/3 = cosh(log 3)!")
    print(f"            Fixed eps=10^-6 Chebyshev degree (ALL N>=5): single={k_s6}, paired={k_p6} (gamma={gam_s:.6f} > log 3)")
    for log10N in (6, 12, 24, 50, 100):
        L = log10N * math.log(10.0)
        delta = 2.0 * (L ** -4)
        a_m, a_u, a_w = math.log(2.0) / (2.0 * L), 0.5 / (L / math.log(L)), gf / 2.0
        # Exact Chebyshev requirement cosh(k * gamma) >= N = e^L <=> k >= acosh(e^L) / gamma [MODERATE-3 FIX]!
        # Note: acosh(e^L) = L + log(2) + log(1 + sqrt(1 - e^{-2L}))/2 = L + log(1 + sqrt(1 - e^{-2L}))
        acosh_N = L + math.log(1.0 + math.sqrt(1.0 - math.exp(-2.0 * L)))
        g_m = math.acosh((1 + a_m) / (1 - a_m))
        g_u = math.acosh((1 + a_u) / (1 - a_u))
        g_w = math.acosh((1 + a_w) / (1 - a_w))
        cm = math.ceil(acosh_N / g_m)
        cu = math.ceil(acosh_N / g_u)
        cw = math.ceil(acosh_N / g_w)
        # Explicitly assert N * max_{[a,1]} |P_k| = e^L / cosh(k*gamma) <= 1 AND (k-1) fails!
        for k_c, g_c in ((cm, g_m), (cu, g_u), (cw, g_w)):
            # log(cosh(x)) = x - log(2) + log1p(exp(-2x))
            assert (k_c * g_c - math.log(2.0) + math.log1p(math.exp(-2.0 * k_c * g_c))) >= L - 1e-12
            assert ((k_c - 1) * g_c - math.log(2.0) + math.log1p(math.exp(-2.0 * (k_c - 1) * g_c))) < L
        bwm = math.ceil(L / math.log(a_m / delta))
        bww = math.ceil(L / math.log(a_w / delta))
        # Conservative Zolotarev bound (L + log 4 guarantees ratio <= 1/N; SV-93 Thm C2.3 uses L + log 2 for <= 2/N) [MINOR-4]
        zm = math.ceil((L + math.log(4.0)) / zolotarev_asym_rate(delta, a_m))
        zw = math.ceil((L + math.log(4.0)) / zolotarev_asym_rate(delta, a_w))
        print(f"            N=10^{log10N:3d} (L={L:5.1f}): Cheb(Mang={cm:4d}, Unif={cu:4d}, Z_cert={cw:3d}) | Asym-BW(Mang={bwm:2d}, Z_cert={bww:2d}) | Asym-Zol(Mang={zm:2d}, Z_cert={zw:2d})")

    # 4B. Live SV-93 high-conductor matrices comparing Z_Mang, Z_unif, actual certified Z_cert, Z_ideal
    w_cert_f = [float(x) for x in w_cert]
    chs_f = [[[float(v) for v in row] for row in band] for band in chs_exact]
    print("  [4B] Live SV-93 high-conductor matrices B_w = P_+ B_{w,0} P_+ (N in {60, 100, 101, 121, 139, 210, 232, 330}):")
    for N in (60, 100, 101, 121, 139, 210, 232, 330):
        Q, L, m_plus = math.isqrt(N), math.log(N), N // 2
        spf = sieve_spf(N)
        is_p = [1 if (i >= 2 and spf[i] == i) else 0 for i in range(N + 1)]
        H_full = build_H_projector(N, Q)
        M_full = build_major_arc_matrix(N, 3, 0.004)

        def proj_Vp(A):
            B = [[0.0] * m_plus for _ in range(m_plus)]
            s2 = 1.0 / math.sqrt(2.0)
            for i in range(m_plus):
                k1, mid1 = i + 1, (2 * (i + 1) == N)
                for j in range(i, m_plus):
                    k2, mid2 = j + 1, (2 * (j + 1) == N)
                    if mid1 and mid2:
                        v = A[k1 - 1][k2 - 1]
                    elif mid1:
                        v = s2 * (A[k1 - 1][k2 - 1] + A[k1 - 1][N - k2 - 1])
                    elif mid2:
                        v = s2 * (A[k1 - 1][k2 - 1] + A[N - k1 - 1][k2 - 1])
                    else:
                        v = 0.5 * (A[k1 - 1][k2 - 1] + A[k1 - 1][N - k2 - 1] + A[N - k1 - 1][k2 - 1] + A[N - k1 - 1][N - k2 - 1])
                    B[i][j] = B[j][i] = v
            return B

        Hp, Mp = proj_Vp(H_full), proj_Vp(M_full)
        T = [[Hp[i][j] - sum(Mp[i][k] * Hp[k][j] for k in range(m_plus)) for j in range(m_plus)] for i in range(m_plus)]
        Sp = [[0.0] * m_plus for _ in range(m_plus)]
        for i in range(m_plus):
            for j in range(i, m_plus):
                Sp[i][j] = Sp[j][i] = sum(Hp[i][k] * T[k][j] for k in range(m_plus))
        eigs_S, VT_S = jacobi_eig(Sp, tol=1e-11, max_sweeps=40, need_vecs=True)
        P_basis = [VT_S[i] for i, ev in enumerate(eigs_S) if ev >= 1.0 - L ** (-4)]
        rk = len(P_basis)
        u_N = sum(1 for k in range(2, m_plus + 1) if is_p[k] and is_p[N - k])

        # Operators: Z_Mang, Z_unif, Z_cert, Z_ideal
        Z_m = [0.0] * N
        Z_m[1] = 1.0
        ps_Q = [p for p in range(2, Q + 1) if is_p[p]]
        for p in ps_Q:
            lp, pk = math.log(p) / L, p
            while pk <= Q:
                for m in range(2 * pk, N, pk):
                    Z_m[m] += lp
                pk *= p
        prod_w, wmax = 1, 0
        for p in ps_Q:
            if prod_w * p < N:
                prod_w *= p
                wmax += 1
            else:
                break
        Z_u = [0.0] * N
        Z_u[1] = 1.0
        for p in ps_Q:
            for m in range(2 * p, N, p):
                Z_u[m] += 1.0 / wmax
        Z_c, _ = build_certified_Zw_and_w(N, w_cert_f, chs_f, layers_meta)
        Z_i = [1.0 if (n == 1 or (n >= 2 and not is_p[n])) else 0.0 for n in range(N)]

        res = {}
        for nm, Z in (("Mang", Z_m), ("Unif", Z_u), ("Cert", Z_c), ("Ideal", Z_i)):
            d0 = [(Z[k] if 2 * k == N else 0.5 * (Z[k] + Z[N - k])) for k in range(1, m_plus + 1)]
            Bw = [[0.0] * rk for _ in range(rk)]
            for i in range(rk):
                vi = P_basis[i]
                for j in range(i, rk):
                    vj = P_basis[j]
                    Bw[i][j] = Bw[j][i] = sum(vi[k] * d0[k] * vj[k] for k in range(m_plus))
            evs, _ = jacobi_eig(Bw, tol=1e-11, max_sweeps=40, need_vecs=False)
            evs.sort()
            n_zero = sum(1 for ev in evs if ev < 1e-9)
            lnz = next((ev for ev in evs if ev >= 1e-9), 0.0)
            res[nm] = (n_zero, lnz, (1.0 / lnz if lnz > 0 else 0.0))
        # Exact null-kernel invariance across ALL FOUR operators!
        assert res["Mang"][0] == res["Unif"][0] == res["Cert"][0] == res["Ideal"][0]
        if u_N == 0:
            assert res["Cert"][0] == 0 and res["Cert"][1] >= gf / 2.0 - 1e-9
        print(f"       N={N:3d} (m+={m_plus:3d}, r+={rk:3d}, u_N={u_N:2d}): ker={res['Cert'][0]:2d} (ALL 4 EQUAL!) | ||B^-1_nz||=(Mang:{res['Mang'][2]:10.2f}, Cert:{res['Cert'][2]:10.2f}, Ideal:{res['Ideal'][2]:10.2f})")

    # 4C. Large primorial B_{w,0} & w_- = 1 - lambda (x) lambda parity-blindness audits
    print("  [4C] Primorial B_{w,0} & w_- parity-blindness audits (N = 210, 2310, 30030):")
    for N in (210, 2310, 30030):
        spf = sieve_spf(N)
        is_p = [1 if (i >= 2 and spf[i] == i) else 0 for i in range(N + 1)]
        Q, L, m_plus = math.isqrt(N), math.log(N), N // 2
        Z_m = [0.0] * N
        Z_m[1] = 1.0
        for p in range(2, Q + 1):
            if is_p[p]:
                lp, pk = math.log(p) / L, p
                while pk <= Q:
                    for m in range(2 * pk, N, pk):
                        Z_m[m] += lp
                    pk *= p
        Z_c, _ = build_certified_Zw_and_w(N, w_cert_f, chs_f, layers_meta)
        b0_m = [(Z_m[k] if 2 * k == N else 0.5 * (Z_m[k] + Z_m[N - k])) for k in range(1, m_plus + 1)]
        b0_c = [(Z_c[k] if 2 * k == N else 0.5 * (Z_c[k] + Z_c[N - k])) for k in range(1, m_plus + 1)]
        nz_m = [v for v in b0_m if v > 1e-12]
        nz_c = [v for v in b0_c if v > 1e-12]
        assert min(nz_c) >= gf / 2.0 - 1e-9
        cnt_below = sum(1 for v in nz_m if v < gf / 2.0)
        # Liouville lambda(n) & parity-flip weight w_-(k, N-k) = 1 - lambda(k)*lambda(N-k)
        lam = [1] * N
        for n in range(2, N):
            lam[n] = -lam[n // spf[n]]
        u_N = sum(1 for k in range(2, m_plus + 1) if is_p[k] and is_p[N - k])
        wm_gold = sum(1 - lam[k] * lam[N - k] for k in range(2, m_plus + 1) if is_p[k] and is_p[N - k])
        wm_mean = sum(1 - lam[k] * lam[N - k] for k in range(1, m_plus + 1)) / m_plus
        assert wm_gold == 0
        Q4 = int(N ** 0.25)
        blind_q4 = sum(1 for n in range(2, N) if (not is_p[n]) and spf[n] > Q4)
        print(f"       N={N:5d}: u_N={u_N:3d}, min_nz(B_Mang,0)={min(nz_m):.6f} ({cnt_below:3d} < g/2), min_nz(B_cert,0)={min(nz_c):.6f} (>= g/2), w_-(Gold)=0, mean(w_-)={wm_mean:.4f}, D=N^(1/4)-blind={blind_q4}")
    print(f"  >>> SUITE 4 COMPLETE PASS ({time.time()-t0:.2f}s) <<<\n")


def main():
    t_all = time.time()
    w_exact, w_cert, phi_V_poly, chs_exact, chs_diff, layers_meta = build_operator_tables()
    real_stats = run_suite_1(w_exact, w_cert, phi_V_poly, chs_exact, chs_diff, layers_meta)
    run_suite_2()
    run_suite_3(real_stats)
    run_suite_4(w_cert, chs_exact, layers_meta)
    print("=" * 84)
    print(f"ALL 4 SUITES PASSED 100% CLEANLY (TOTAL TIME: {time.time()-t_all:.2f}s)!")
    print("HONEST REMINDER: Integer Binary Goldbach (1+1) is NOT proved and w_- is NOT broken.")
    print("=" * 84)


if __name__ == "__main__":
    main()
