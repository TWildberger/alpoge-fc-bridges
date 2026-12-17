# Alpöge–Anonymous–Claude Formal Conjectures Bridges (Waves 1 & 2)

**Author:** Tyler Wildberger  
**License:** Apache-2.0 (retaining upstream Apache-2.0 attribution to `google-deepmind/formal-conjectures` and `AndrewVSutherland/alpoge-anon-claude`)  
**Toolchain:** Lean `v4.34.1` · Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`

Zero-`sorry`, standard-axiom (`[propext, Classical.choice, Quot.sound]`) Lean 4 implication bridges and specification-alignment audits connecting headline and standalone statements of [`AndrewVSutherland/alpoge-anon-claude`](https://github.com/AndrewVSutherland/alpoge-anon-claude) to open and unlinked declarations in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (commit `dafc97c4`).

---

## Modules & Verified Implications

### 1. `FermatCatalanFullBridge.lean` — Closing the `m, n, k ≤ 6` Gap of `FermatCatalanBridge.lean`

In `AndrewVSutherland/alpoge-anon-claude/further/formal-conjectures/FermatCatalanBridge.lean`, `FourTermMixedExponents.Statement` (project 12) bounded `FermatCatalanSet` only when all three exponents satisfy `m, n, k ≥ 7`, leaving open the hyperbolic exponent triples with some exponent `≤ 6` (such as `(2, 3, 7)`, `(2, 3, 8)`, `(2, 3, 9)`, `(2, 4, 5)`, …).

`FermatCatalanFullBridge.lean` closes that gap across **all** positive integer exponents satisfying $\frac{1}{m} + \frac{1}{n} + \frac{1}{k} < 1$ via Hurwitz's elementary bound $\frac{1}{m} + \frac{1}{n} + \frac{1}{k} \le \frac{41}{42}$ (`hurwitz_reciprocal_sum_le`) and `AbcInequalityRationals.Statement` at $n_0 = 42$ ($\varepsilon = 1/43$, $K = \operatorname{tower}(3, 594)$, $\frac{41}{42} \cdot \frac{44}{43} = \frac{902}{903} < 1$):

- `hurwitz_reciprocal_sum_le`: $0 < m, n, k \land \frac{1}{m} + \frac{1}{n} + \frac{1}{k} < 1 \implies \frac{1}{m} + \frac{1}{n} + \frac{1}{k} \le \frac{41}{42}$.
- `fc_fermatCatalan_explicit_le_of_abcInequalityRationals`: From `AbcInequalityRationals.Statement`, **every** $(A, B, C) \in \text{FermatCatalanSet}$ satisfies $A, B, C \le (\operatorname{tower}\, 3\, 594)^{903}$.
- `fc_fermatCatalan_of_abcInequalityRationals`: `AbcInequalityRationals.Statement → FC.FermatCatalanConjecture.fermatCatalanConjecture` (`FermatCatalanSet.Finite`).
- `fc_fermatCatalan_of_abc`: `FC.ABC.lt_constant_mul_statement → FC.FermatCatalanConjecture.fermatCatalanConjecture`.
- `fc_darmon_granville_of_abcInequalityRationals`: `AbcInequalityRationals.Statement → FC.FermatCatalanConjecture.darmon_granville_statement` across all hyperbolic exponent triples.
- `fc_beal_above_bound_of_abcInequalityRationals`: From `AbcInequalityRationals.Statement` (plus `fermatLastTheoremThree` at $(3,3,3)$), Beal's conjecture ($1 < \gcd(A, B, C)$) holds for **all** exponents $x, y, z > 2$ whenever $C^z > (\operatorname{tower}\, 3\, 594)^{903}$.

### 2. `ExtendedRiemannAndArtinBridge.lean` — Dedekind-Zeta Analytic Continuation Bridge to `ERH` & Artin's Primitive Root Conjecture

Bridges `ExtendedRiemannHypothesis.Statement` (`statements/ExtendedRiemannHypothesis.lean`, project 14, formulated via an entire regularized function $Z_a(s) = (s - 1)\zeta_F(s)$ for $\operatorname{Re} s > 1$) to `FormalConjectures/Millennium/RiemannHypothesis.lean` (`ERH.ExtendedRiemannHypothesis`, formulated over arbitrary analytic continuations holomorphic on $\mathbb{C} \setminus \{1\}$) and `FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean` (`HooleyHypothesis a` and all four open Artin primitive-root density theorems):

- `fc_extended_riemann_hypothesis_of_alpoge`: `ExtendedRiemannHypothesis.Statement → FC.ERH.extended_riemann_hypothesis_statement` (proved via two-stage analytic continuation uniqueness across the overlapping convex half-planes $\{\operatorname{Im} z > 0\}$ and $\{\operatorname{Re} z < 1\}$ inside $\mathbb{C} \setminus \{1\}$).
- `fc_hooleyHypothesis_of_alpoge`: `ExtendedRiemannHypothesis.Statement → ∀ a : ℤ, FC.ArtinPrimitiveRootsConjecture.HooleyHypothesis a`.
- `fc_artin_parts_i_of_alpoge`, `fc_artin_parts_ii_of_alpoge`, `fc_artin_power_not_modeq_one_of_alpoge`, `fc_artin_power_modeq_one_of_alpoge`: Composes `fc_hooleyHypothesis_of_alpoge` with the four Palomar-registered conditional Hooley theorems (`PALOMAR-2026-12-09-000042`, Skyler Niedzielski) to discharge all four open statements of `ArtinPrimitiveRootsConjecture.lean`.

### 3. `ErdosSzemerediBridge.lean` — Erdős Problem #52 (Sum–Product Conjecture, `JSP-000075`)

Bridges `ErdosSzemeredi.Statement` (`statements/ErdosSzemeredi.lean`, project 03) unconditionally to `FormalConjectures/ErdosProblems/52.lean` (`Erdos52.erdos_52`):

- `fc_erdos_52_of_manyTerms`: `ManyTerms → FC.Erdos52.erdos_52_statement` (specializing `ManyFoldWith` at $h = 2$, $d = 1$, $F = \mathbb{Q}$ with $C = 1 / ((K : \mathbb{R}) + 1)$, proving `sums 2` / `prods 2` coincide with pointwise `A + A` / `A * A` under $\mathbb{Z} \hookrightarrow \mathbb{Q}$, and handling $A = \emptyset$, $\#A = 1$, and $0 \in A$).
- `fc_erdos_52_of_alpoge`: `ErdosSzemeredi.Statement → FC.Erdos52.erdos_52_statement`.

### 4. `Erdos936Bridge.lean` — Erdős Problem #936 (All Four Powerful Variants)

Bridges `AbcInequalityRationals.Statement` (`statements/AbcInequalityRationals.lean`, project 11, instantiated at $n = 1$, $\varepsilon = 1/2$, $K = \operatorname{tower}(3, 102)$) unconditionally to all four open theorems in `FormalConjectures/ErdosProblems/936.lean` via fourth-power `rpow` elimination ($X \le K^4 \cdot \operatorname{rad}(X)^6$) and an elementary binomial-coefficient Chebyshev induction ($\operatorname{rad}(n!) \le 4^n$):

- `fc_erdos_936_two_pow_add_one_of_alpoge`: `AbcInequalityRationals.Statement → EventuallyNotPowerful (2 ^ · + 1)`
- `fc_erdos_936_two_pow_sub_one_of_alpoge`: `AbcInequalityRationals.Statement → EventuallyNotPowerful (2 ^ · - 1)`
- `fc_erdos_936_factorial_add_one_of_alpoge`: `AbcInequalityRationals.Statement → EventuallyNotPowerful (·! + 1)`
- `fc_erdos_936_factorial_sub_one_of_alpoge`: `AbcInequalityRationals.Statement → EventuallyNotPowerful (·! - 1)`

### 5. `SerreUniformityBridge.lean` — Serre's Uniformity Conjecture over `ℚ` & Non-CM Specification Gap

Connects `SerreUniformityQuestion.Statement` (`statements/SerreUniformityQuestion.lean`, projects 04/06/07/08) to `FormalConjectures/Paper/SerreUniformity.lean` (`SerreUniformity.serre_uniformity`):

- `full_imp_hasFullTorsionAction`: **Unconditional Galois-action bridge** proving `GaloisImages.Full E p → FC.SerreUniformity.HasFullTorsionAction E p` for every `NeZero p` via `ZMod p`-linearity of additive endomorphisms and `Matrix.GeneralLinearGroup.toLin` (requiring no rank-2 elliptic torsion structure theorem).
- `fc_serre_uniformity_above_of_withoutCM`: **Unconditional on CM classification** for every elliptic curve $E / \mathbb{Q}$ satisfying `WithoutComplexMultiplication E` and prime $p > 2^{2^{161}}$.
- `fc_serre_uniformity_of_alpoge`: Full bridge to `FC.SerreUniformity.serre_uniformity_statement` ($C = 2^{2^{161}}$) isolating `RationalCMJInvariantClassification` (the 13 rational CM $j$-invariants across all 9 fundamental and 4 non-maximal imaginary-quadratic orders of class number one plus period-lattice uniformization).

### 6. `EllipticDivisibilityBridge.lean` — Silverman's Primitive Divisor Theorem & Finite-Bad-Prime Elimination

Connects `EllipticPrimitiveDivisors.Statement` (`further/statements/EllipticPrimitiveDivisors.lean`, project 05) to `FormalConjectures/Wikipedia/EllipticDivisibilitySequence.lean` (`silverman_eds_primitive_prime_divisors`):

- `xDen_hasPrimitivePrimeDivisor_atTop_of_alpoge`: Unconditional primitive-divisor theorem for scaling-minimal short-Weierstrass denominator sequences $n \mapsto \operatorname{xDen}(|n| \cdot P)$ above the uniform explicit threshold `uniformThreshold`.
- `eventually_hasPrimitivePrimeDivisor_of_goodPrimeSupport`: **Unconditional rank-of-apparition elimination theorem** proving that any finite set of excluded bad/denominator/scaling primes $S$ can contribute primitive divisors at finitely many indices ($\le \sup_{p \in S} \operatorname{firstApparition}(P, p)$), transferring eventual primitive divisors to $W : \mathbb{Z} \to \mathbb{Z}$.
- `fc_silverman_eds_primitive_prime_divisors_of_alpoge`: Full bridge isolating Mathlib `v4.34.1`'s missing local good-reduction division-polynomial valuation comparison as `DivisionPolynomialGoodReductionSupport`.

---

## Verification

In a Lean `v4.34.1` workspace with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lake exe cache get`):

```bash
lake env lean FermatCatalanFullBridge.lean
lake env lean ExtendedRiemannAndArtinBridge.lean
lake env lean ErdosSzemerediBridge.lean
lake env lean Erdos936Bridge.lean
lake env lean SerreUniformityBridge.lean
lake env lean EllipticDivisibilityBridge.lean
```

Every `#print axioms` check outputs solely `[propext, Classical.choice, Quot.sound]`. See [`SPECIFICATION_AUDIT_AND_BOUNTY_DOSSIER.md`](SPECIFICATION_AUDIT_AND_BOUNTY_DOSSIER.md) for the specification-alignment audit notes.
