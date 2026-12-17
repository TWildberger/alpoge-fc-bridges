# Alpöge–Anonymous–Claude Formal Conjectures Bridges: Full Fermat–Catalan & Extended Riemann / Artin Primitive Roots

**Author:** Tyler Wildberger  
**License:** Apache-2.0 (retaining upstream Apache-2.0 attribution to `google-deepmind/formal-conjectures` and `AndrewVSutherland/alpoge-anon-claude`)  
**Toolchain:** Lean `v4.34.1` · Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`

Zero-`sorry`, standard-axiom (`[propext, Classical.choice, Quot.sound]`) Lean 4 implication bridges connecting the published headline statements of [`AndrewVSutherland/alpoge-anon-claude`](https://github.com/AndrewVSutherland/alpoge-anon-claude) (`statements/AbcInequalityRationals.lean`, project 11; `statements/ExtendedRiemannHypothesis.lean`, project 14) to open declarations in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (commit `dafc97c4`).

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

## Verification

In a Lean `v4.34.1` workspace with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lake exe cache get`):

```bash
lake env lean FermatCatalanFullBridge.lean
lake env lean ExtendedRiemannAndArtinBridge.lean
```

Every `#print axioms` check outputs solely `[propext, Classical.choice, Quot.sound]`.
