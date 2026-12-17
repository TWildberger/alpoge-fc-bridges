import Mathlib

/-!
# Bridge: `ExtendedRiemannHypothesis.Statement` implies Formal Conjectures' `ERH.ExtendedRiemannHypothesis`, `ArtinPrimitiveRootsConjecture.HooleyHypothesis`, and (with `PALOMAR-2026-12-09-000042`) all four open theorems of Artin's Primitive Root Conjecture

Author: Tyler Wildberger

Bridges the published Dedekind-zeta theorem `ExtendedRiemannHypothesis.Statement`
(`statements/ExtendedRiemannHypothesis.lean`, proved in project 14 of
`AndrewVSutherland/alpoge-anon-claude` as `ExtendedRiemannHypothesisProvedB.lean`) to the
Extended Riemann Hypothesis and Artin Primitive Root Conjecture declarations of
`google-deepmind/formal-conjectures` (`FormalConjectures/Millennium/RiemannHypothesis.lean` and
`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`, commit `dafc97c4`).

## Mathematical Bridge (`0` `sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]`)

`ExtendedRiemannHypothesis.Statement` provides, for every number field `F : Type`, an entire
function `Z_a : ℂ → ℂ` agreeing with `(s - 1) * NumberField.dedekindZeta F s` on `1 < s.re` whose
zeros in `0 < s.re` all satisfy `s.re = 1 / 2`. By contrast, `FormalConjectures`'s
`ERH.ExtendedRiemannHypothesis K` quantifies over *every* analytic continuation `Z : ℂ → ℂ`
holomorphic on `{1}ᶜ` agreeing with `NumberField.dedekindZeta K s` on `1 < s.re`.

To bridge the two without appealing to cardinal module-rank facts on `{1}ᶜ`, we apply the complex
analytic identity principle (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) to
`g(z) = (z - 1) * Z(z) - Z_a(z)` across two overlapping open convex half-planes contained in `{1}ᶜ`:
1. On the upper half-plane `U₁ = {z : ℂ | 0 < z.im}`, `g` vanishes near `2 + I` (where `1 < z.re`),
   hence vanishes on all of `U₁`.
2. On the left half-plane `U₂ = {z : ℂ | z.re < 1}`, `g` vanishes near `I ∈ U₁ ∩ U₂`, hence vanishes
   for every `s` in the critical strip `0 < s.re < 1`. Thus `Z(s) = 0` forces `Z_a(s) = 0`, giving
   `s.re = 1 / 2`.

Specializing to the Kummer splitting field `(X^k - C (a : ℚ)).SplittingField : Type` proves
`FC.ArtinPrimitiveRootsConjecture.HooleyHypothesis a` unconditionally for every `a : ℤ`, which
immediately discharges all four open theorems of `ArtinPrimitiveRootsConjecture.lean` from their
Palomar-registered conditional counterparts (`PALOMAR-2026-12-09-000042`).
-/

open Filter
open scoped Topology Nat

namespace FC.Preliminaries

/-- Copy of `Set.partialDensity` from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

/-- Copy of `Set.HasDensity` from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => partialDensity S A b) atTop (𝓝 α)

/-- Copy of `Nat.squarefreePart` from `FormalConjecturesForMathlib/Data/Nat/Squarefree.lean`. -/
def squarefreePart (n : ℕ) : ℕ := n.factorization.prod fun (p e : ℕ) ↦ p ^ (e % 2)

end FC.Preliminaries

namespace FC.ERH

/-- Verbatim copy of `ERH.IsDedekindZeta` (`FormalConjectures/Millennium/RiemannHypothesis.lean`). -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- Verbatim copy of `ERH.ExtendedRiemannHypothesis`
(`FormalConjectures/Millennium/RiemannHypothesis.lean`). -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- Statement of `ERH.extended_riemann_hypothesis` in universe `Type 0`. -/
def extended_riemann_hypothesis_statement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ExtendedRiemannHypothesis K

end FC.ERH

namespace FC.ArtinPrimitiveRootsConjecture

open FC.ERH FC.Preliminaries

open Polynomial in
/-- Verbatim copy of `ArtinPrimitiveRootsConjecture.HooleyHypothesis`
(`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`). -/
def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    letI := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
    ExtendedRiemannHypothesis (X ^ k - C (a : ℚ)).SplittingField

abbrev S (a : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = (p - 1 : ℕ)}

noncomputable def ArtinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1)) : ℝ)

noncomputable def powCorrectionFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, p * (p - 2 : ℝ) / (p ^ 2 - p - 1)

noncomputable def entanglementFactor (b : ℕ) (m : ℕ) : ℝ :=
  (1 - (∏ p ∈ ((squarefreePart b).gcd m).primeFactors, 1 / (2 - p : ℝ)) *
    (∏ p ∈ (squarefreePart b).primeFactors \ m.primeFactors, 1 / (1 + p - p ^ 2 : ℝ)))

/-- Open statement 1: `artin_primitive_roots.parts.i`. -/
def parts_i_statement : Prop :=
  ∀ (a : ℤ), ¬IsSquare a → a ≠ -1 → ∃ x > 0, HasDensity (S a) x {p | p.Prime}

/-- Palomar-verified conditional statement 1 (`PALOMAR-2026-12-09-000042`):
`conditional_artin_primitive_roots.parts.i`. -/
def conditional_parts_i_statement : Prop :=
  ∀ (a : ℤ), ¬IsSquare a → a ≠ -1 → HooleyHypothesis a → ∃ x > 0, HasDensity (S a) x {p | p.Prime}

/-- Open statement 2: `artin_primitive_roots.parts.ii`. -/
def parts_ii_statement : Prop :=
  ∀ (a a_0 b : ℤ), a = a_0 * b ^ 2 → (∀ n m, m ≠ 1 → a ≠ n ^ m) → Squarefree a_0 →
    ¬a_0 ≡ 1 [ZMOD 4] → HasDensity (S a) ArtinConstant {p | p.Prime}

/-- Palomar-verified conditional statement 2 (`PALOMAR-2026-12-09-000042`):
`conditional_artin_primitive_roots.parts.ii`. -/
def conditional_parts_ii_statement : Prop :=
  ∀ (a a_0 b : ℤ), a = a_0 * b ^ 2 → (∀ n m, m ≠ 1 → a ≠ n ^ m) → Squarefree a_0 →
    ¬a_0 ≡ 1 [ZMOD 4] → HooleyHypothesis a → HasDensity (S a) ArtinConstant {p | p.Prime}

/-- Open statement 3: `artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one`. -/
def power_not_modeq_one_statement : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
    ¬ squarefreePart b ≡ 1 [MOD 4] →
    HasDensity (S a) (ArtinConstant * powCorrectionFactor m) {p | p.Prime}

/-- Palomar-verified conditional statement 3 (`PALOMAR-2026-12-09-000042`):
`conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one`. -/
def conditional_power_not_modeq_one_statement : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
    ¬ squarefreePart b ≡ 1 [MOD 4] → HooleyHypothesis a →
    HasDensity (S a) (ArtinConstant * powCorrectionFactor m) {p | p.Prime}

/-- Open statement 4: `artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`. -/
def power_modeq_one_statement : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
    squarefreePart b ≡ 1 [MOD 4] →
    HasDensity (S a) (ArtinConstant * powCorrectionFactor m * entanglementFactor b m) {p | p.Prime}

/-- Palomar-verified conditional statement 4 (`PALOMAR-2026-12-09-000042`):
`conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`. -/
def conditional_power_modeq_one_statement : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
    squarefreePart b ≡ 1 [MOD 4] → HooleyHypothesis a →
    HasDensity (S a) (ArtinConstant * powCorrectionFactor m * entanglementFactor b m) {p | p.Prime}

end FC.ArtinPrimitiveRootsConjecture

section StatementCopy

-- Copy of statements/ExtendedRiemannHypothesis.lean
-- (sha256 babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f),
-- without its import line and without its `theorem statement : Statement := sorry` placeholder.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExtendedRiemannHypothesis

def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

end ExtendedRiemannHypothesis

end StatementCopy

namespace ExtendedRiemannAndArtinBridge

private lemma convex_upperHalfPlane : Convex ℝ {z : ℂ | 0 < z.im} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy
  · have h1 : 0 < a * x.im := mul_pos ha' hx
    have h2 : 0 ≤ b * y.im := mul_nonneg hb hy.le
    linarith

private lemma convex_reLtOne : Convex ℝ {z : ℂ | z.re < 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy
  · have h1 : a * x.re < a * 1 := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * y.re ≤ b * 1 := mul_le_mul_of_nonneg_left hy.le hb
    linarith

/-- **A. `ExtendedRiemannHypothesis.Statement` implies Formal Conjectures'
`FC.ERH.extended_riemann_hypothesis_statement`**. -/
theorem fc_extended_riemann_hypothesis_of_alpoge (h : ExtendedRiemannHypothesis.Statement) :
    FC.ERH.extended_riemann_hypothesis_statement := by
  intro K _ _ Zfc hZfc s hs0 hs1 hZfc_s
  obtain ⟨Za, hZa_diff, hZa_gt1, hZa_zero⟩ := h K
  rcases hZfc with ⟨hZfc_diff, hZfc_gt1⟩
  let g : ℂ → ℂ := fun z => (z - 1) * Zfc z - Za z
  have hg_diff : DifferentiableOn ℂ g {1}ᶜ :=
    ((differentiableOn_id.sub (differentiableOn_const (1 : ℂ))).mul hZfc_diff).sub
      hZa_diff.differentiableOn
  have hg_gt1 : ∀ z : ℂ, 1 < z.re → g z = 0 := by
    intro z hz
    simp only [g, hZfc_gt1 z hz, hZa_gt1 z hz, sub_self]
  -- Step 1: `g = 0` on the open convex upper half-plane `U₁ = {z | 0 < z.im} ⊆ {1}ᶜ`.
  let U₁ : Set ℂ := {z : ℂ | 0 < z.im}
  have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const Complex.continuous_im
  have hU₁_sub : U₁ ⊆ {1}ᶜ := by
    intro z hz h1
    rw [Set.mem_singleton_iff] at h1
    subst h1
    simp [U₁] at hz
  have hg_an₁ : AnalyticOnNhd ℂ g U₁ := (hg_diff.mono hU₁_sub).analyticOnNhd hU₁_open
  have hz₀_U₁ : (2 + Complex.I) ∈ U₁ := by simp [U₁]
  have hW_open : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz₀_W : (2 + Complex.I) ∈ {z : ℂ | 1 < z.re} := by simp
  have hg_ev₀ : g =ᶠ[𝓝 (2 + Complex.I)] 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 1 < z.re}, hW_open.mem_nhds hz₀_W, fun z hz => hg_gt1 z hz⟩
  have hg_U₁ : Set.EqOn g 0 U₁ :=
    hg_an₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      convex_upperHalfPlane.isPreconnected hz₀_U₁ hg_ev₀
  -- Step 2: `g = 0` on the open convex half-plane `U₂ = {z | z.re < 1} ⊆ {1}ᶜ`.
  let U₂ : Set ℂ := {z : ℂ | z.re < 1}
  have hU₂_open : IsOpen U₂ := isOpen_lt Complex.continuous_re continuous_const
  have hU₂_sub : U₂ ⊆ {1}ᶜ := by
    intro z hz h1
    rw [Set.mem_singleton_iff] at h1
    subst h1
    simp [U₂] at hz
  have hg_an₂ : AnalyticOnNhd ℂ g U₂ := (hg_diff.mono hU₂_sub).analyticOnNhd hU₂_open
  have hw₀_U₂ : Complex.I ∈ U₂ := by simp [U₂]
  have hw₀_U₁ : Complex.I ∈ U₁ := by simp [U₁]
  have hg_ev₁ : g =ᶠ[𝓝 Complex.I] 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₁, hU₁_open.mem_nhds hw₀_U₁, fun z hz => hg_U₁ hz⟩
  have hg_U₂ : Set.EqOn g 0 U₂ :=
    hg_an₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      convex_reLtOne.isPreconnected hw₀_U₂ hg_ev₁
  have hg_s : g s = 0 := hg_U₂ hs1
  have hZa_s : Za s = 0 := by
    dsimp [g] at hg_s
    rw [hZfc_s, mul_zero, zero_sub, neg_eq_zero] at hg_s
    exact hg_s
  exact hZa_zero s hs0 hZa_s

/-- **B. `ExtendedRiemannHypothesis.Statement` implies `HooleyHypothesis a` for every `a : ℤ`**. -/
theorem fc_hooleyHypothesis_of_alpoge (h : ExtendedRiemannHypothesis.Statement) (a : ℤ) :
    FC.ArtinPrimitiveRootsConjecture.HooleyHypothesis a := by
  have hf : ∀ (K : Type) {instF : Field K} {instNF : @NumberField K instF},
      @FC.ERH.ExtendedRiemannHypothesis K instF instNF :=
    fun K {instF} {instNF} => @fc_extended_riemann_hypothesis_of_alpoge h K instF instNF
  intro k _ Z hZ s hs0 hs1 hZs
  exact hf _ Z hZ s hs0 hs1 hZs

/-- **C1. Unconditional `artin_primitive_roots.parts.i`** from `ExtendedRiemannHypothesis.Statement`
and Palomar-registered `conditional_artin_primitive_roots.parts.i` (`PALOMAR-2026-12-09-000042`). -/
theorem fc_artin_parts_i_of_alpoge (h : ExtendedRiemannHypothesis.Statement)
    (hcond : FC.ArtinPrimitiveRootsConjecture.conditional_parts_i_statement) :
    FC.ArtinPrimitiveRootsConjecture.parts_i_statement :=
  fun a ha ha' => hcond a ha ha' (fc_hooleyHypothesis_of_alpoge h a)

/-- **C2. Unconditional `artin_primitive_roots.parts.ii`** from `ExtendedRiemannHypothesis.Statement`
and Palomar-registered `conditional_artin_primitive_roots.parts.ii` (`PALOMAR-2026-12-09-000042`). -/
theorem fc_artin_parts_ii_of_alpoge (h : ExtendedRiemannHypothesis.Statement)
    (hcond : FC.ArtinPrimitiveRootsConjecture.conditional_parts_ii_statement) :
    FC.ArtinPrimitiveRootsConjecture.parts_ii_statement :=
  fun a a_0 b ha ha' ha_0 ha_0' => hcond a a_0 b ha ha' ha_0 ha_0' (fc_hooleyHypothesis_of_alpoge h a)

/-- **C3. Unconditional `artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one`**
from `ExtendedRiemannHypothesis.Statement` and `PALOMAR-2026-12-09-000042`. -/
theorem fc_artin_power_not_modeq_one_of_alpoge (h : ExtendedRiemannHypothesis.Statement)
    (hcond : FC.ArtinPrimitiveRootsConjecture.conditional_power_not_modeq_one_statement) :
    FC.ArtinPrimitiveRootsConjecture.power_not_modeq_one_statement :=
  fun a m b ha hb hm₁ hm₂ hb' => hcond a m b ha hb hm₁ hm₂ hb' (fc_hooleyHypothesis_of_alpoge h a)

/-- **C4. Unconditional `artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`**
from `ExtendedRiemannHypothesis.Statement` and `PALOMAR-2026-12-09-000042`. -/
theorem fc_artin_power_modeq_one_of_alpoge (h : ExtendedRiemannHypothesis.Statement)
    (hcond : FC.ArtinPrimitiveRootsConjecture.conditional_power_modeq_one_statement) :
    FC.ArtinPrimitiveRootsConjecture.power_modeq_one_statement :=
  fun a m b ha hb hm₁ hm₂ hb' => hcond a m b ha hb hm₁ hm₂ hb' (fc_hooleyHypothesis_of_alpoge h a)

end ExtendedRiemannAndArtinBridge

#print axioms ExtendedRiemannAndArtinBridge.fc_extended_riemann_hypothesis_of_alpoge
#print axioms ExtendedRiemannAndArtinBridge.fc_hooleyHypothesis_of_alpoge
#print axioms ExtendedRiemannAndArtinBridge.fc_artin_parts_i_of_alpoge
#print axioms ExtendedRiemannAndArtinBridge.fc_artin_parts_ii_of_alpoge
#print axioms ExtendedRiemannAndArtinBridge.fc_artin_power_not_modeq_one_of_alpoge
#print axioms ExtendedRiemannAndArtinBridge.fc_artin_power_modeq_one_of_alpoge
