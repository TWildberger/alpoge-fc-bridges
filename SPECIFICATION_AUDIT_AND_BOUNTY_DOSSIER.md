# Cross-Lab Specification Audit & Zero-Prior-Art Bounty Dossier (2026-12-17)

## 1. Cross-Lab Specification Alignment Findings (`alpoge-anon-claude` vs. `openai/math` vs. `FormalConjectures`)

1. **`openai/math/lean/ComparatorChallenges/*.lean` Reuse vs. `alpoge-anon-claude` Independent Specs:**
   - Direct inspection of `openai/math` (`Schanuel.lean`, `Beal.lean`, `ClassicalABC.lean`, `ExtendedRiemannHypothesis.lean`, `RiemannZetaValues.lean`, `AlgebraicIndependenceEPi.lean`, `TranscendentalExpExp.lean`) confirms that OpenAI forked `google-deepmind/formal-conjectures` statement files directly (`This file was modified`, replacing `FormalConjecturesUtil` with `Mathlib`).
   - By contrast, `AndrewVSutherland/alpoge-anon-claude` (`41` headline + `60` standalone statements) states theorems with independent explicit-constant and analytic-uniformization definitions—creating genuine semantic translation obligations rather than trivial syntactic renames.
2. **Two Isolated Semantic Translation Obligations (`SerreUniformityBridge` & `EllipticDivisibilityBridge`):**
   - **Serre Uniformity (`RationalCMJInvariantClassification`):** While the mod-`p` surjectivity predicates (`GaloisImages.Full E p` and `FC.SerreUniformity.HasFullTorsionAction E p`) bridge unconditionally over stock Mathlib `v4.34.1` (`full_imp_hasFullTorsionAction`), the non-CM hypotheses differ structurally: `alpoge-anon-claude` quantifies analytically over complex `PeriodPair` lattices (`WithoutComplexMultiplication E`), whereas `FormalConjectures` excludes the finite 13-element rational `Finset ℚ` `cmJInvariants`. Bridging the two requires not only Baker–Heegner–Stark (9 fundamental class-number-1 discriminants) but also the 4 non-maximal class-number-1 imaginary-quadratic orders and complex Weierstrass period realization.
   - **Elliptic Divisibility Sequences (`DivisionPolynomialGoodReductionSupport`):** `EllipticPrimitiveDivisors.Statement` proves a uniform primitive-divisor threshold on `xDen (n • P)` for scaling-minimal integral short Weierstrass curves, whereas `FormalConjectures` formulates `IsNonsingularEDS W` via `(W n : ℚ) = (E.ψ n).evalEval x y` on arbitrary rational Weierstrass models. Our `eventually_hasPrimitivePrimeDivisor_of_goodPrimeSupport` proves unconditionally that any finite bad/scaling/denominator prime set `S` vanishes past `S.sup (firstApparition P)`, isolating the remaining gap strictly to Mathlib `v4.34.1`'s local good-reduction valuation of `WeierstrassCurve.ψ`.

---

## 2. Exhaustive Zero-Prior-Art Bounty Audit (`TheJustinSunPrize/awards` × `teorth/erdosproblems` × `plby/lean-proofs` × `Palomar`)

Across all `1,072` `TheJustinSunPrize/awards` catalog entries, all `577` open pull requests (`pages 1–6`, `page 7 = 0`), all `605` formalized Erdős files in `plby/lean-proofs`, and all `1,103` records in `teorth/erdosproblems/data/problems.yaml`:

- Only **11** solved Erdős problems remain `formal_status: unformalized` in `teorth/erdosproblems` while absent from `plby/lean-proofs`: `#81, #96, #97, #108, #131, #143, #216, #293, #304, #504, #857`.
- Nine of those eleven (`#81, #108, #131, #143, #216, #293, #304, #504, #857`) already have active open PRs on `TheJustinSunPrize/awards`.
- **The Final 3 Virgin / Unclaimed Targets with `0` Open PRs:**
  1. **`JSP-000075` (Erdős Problem #52 — Sum–Product Conjecture, Historical \$250 Bounty):** `0` open PRs on `TheJustinSunPrize/awards`, `0` Palomar entries, and `0` prior bridges in `alpoge-anon-claude` — **bridge completed and kernel-verified tonight in `ErdosSzemerediBridge.lean`**.
  2. **`JSP-000109` / Erdős Problem #96 & `Erdős Problem #97` (`FormalConjectures/ErdosProblems/97.lean`, \$100 Prize):**
     - `JSP-000109` (`Erdős #96`, convex polygon unit-distance `O(n)` disproof by Kruer–Kohlmeyer–Price 2026) is still listed `Open | Lean proof: No` on `TheJustinSunPrize/awards` with **`0` open PRs** and `formal_status: unformalized` in `teorth/erdosproblems`.
     - In `FormalConjectures/ErdosProblems/97.lean`, **`erdos_97.variants.three_unit_distance`** (Fishburn & Reeds 1992: explicit 20-vertex convex polygon in `ℝ²` where every vertex has `3` unit-distance neighbors) and **`erdos_97`** (`4` equidistant neighbors, Edelsbrunner & Hajnal 1991) have **no `formal_proof` link, no `plby` file, and no Palomar entry**.
  3. **`FormalConjectures/ErdosProblems/90.lean` — `sawin_lattice_reduction` (Sawin May 2026 Lemma 2):**
     - Inside the \$500 Unit Distance disproof file `90.lean`, `sawin_totally_real_tower` and `polynomial_lower_bound` already carry `formal_proof` links, leaving **`sawin_lattice_reduction`** (a self-contained 1-page pigeonhole/averaging lemma over `[-R, R]^(2d)` in `ℝ^(2d)`) completely unlinked and ready for a standalone Palomar / `FormalConjectures` submission.
