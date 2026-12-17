import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Bridge: `ErdosSzemeredi.Statement` implies Erdős Problem #52 (`Erdos52.erdos_52`, Sum-Product Conjecture)

Author: Tyler Wildberger

Bridges the published headline statement `ErdosSzemeredi.Statement`
(`statements/ErdosSzemeredi.lean`, proved in project 03 as `ErdosSzemerediProved.lean` of
`AndrewVSutherland/alpoge-anon-claude`) to `FormalConjectures/ErdosProblems/52.lean`
(`Erdos52.erdos_52`, commit `dafc97c4` of `google-deepmind/formal-conjectures`).

* `FC.Erdos52.erdos_52_statement`: copy of the open theorem statement `Erdos52.erdos_52`
  from `FormalConjectures/ErdosProblems/52.lean`.
* `ErdosSzemeredi`: copy of `statements/ErdosSzemeredi.lean`
  (sha256 `2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384`), without its
  import line and placeholder `sorry`.
* `ErdosSzemerediBridge.fc_erdos_52_of_manyTerms` and
  `ErdosSzemerediBridge.fc_erdos_52_of_alpoge`: specializing `ManyTerms` at `h = 2`, `d = 1`,
  `F = ℚ` establishes `FC.Erdos52.erdos_52_statement` across all finite subsets `A : Finset ℤ`
  (handling `A = ∅`, `0 ∈ A`, and `#A = 1` unconditionally).
-/

open scoped Pointwise

namespace FC.Erdos52

/--
Let $A$ be a finite set of integers. Is it true that for every $\epsilon > 0$
$\max(\lvert A + A\rvert, \lvert AA\rvert) \gg_\epsilon \lvert A\rvert^{2 - \epsilon}$?
(`FormalConjectures/ErdosProblems/52.lean`, commit `dafc97c4`).
-/
def erdos_52_statement : Prop := ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε)

end FC.Erdos52

section StatementCopy

-- Copy of statements/ErdosSzemeredi.lean (sha256 2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384),
-- without its import line and without its `theorem statement : Statement := sorry` placeholder.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ErdosSzemeredi

noncomputable section

namespace Corollaries.SumProduct

open Finset Module

open scoped Pointwise Classical

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

end Corollaries.SumProduct

end

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

noncomputable section

namespace Corollaries.SumProduct.ExplicitConstantsForm

open Finset Module AbcStatement

open scoped Pointwise Classical

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end Corollaries.SumProduct.ExplicitConstantsForm

end

def Statement : Prop :=
  Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧ Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms

end ErdosSzemeredi

end StatementCopy

namespace ErdosSzemerediBridge

open ErdosSzemeredi ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm
open scoped Pointwise Classical

private def intToRatEmb : ℤ ↪ ℚ := ⟨Int.cast, Int.cast_injective⟩

private lemma sums_two_eq_add (B : Finset ℚ) : sums 2 B = B + B := by
  ext y
  simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Fin.sum_univ_two]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Finset.add_mem_add (hx 0) (hx 1)
  · intro hy
    rcases Finset.mem_add.mp hy with ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], ?_, by simp⟩
    intro i
    fin_cases i <;> simpa

private lemma prods_two_eq_mul (B : Finset ℚ) : prods 2 B = B * B := by
  ext y
  simp only [prods, Finset.mem_image, Fintype.mem_piFinset, Fin.prod_univ_two]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Finset.mul_mem_mul (hx 0) (hx 1)
  · intro hy
    rcases Finset.mem_mul.mp hy with ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], ?_, by simp⟩
    intro i
    fin_cases i <;> simpa

private lemma map_intToRat_add (A : Finset ℤ) :
    A.map intToRatEmb + A.map intToRatEmb = (A + A).map intToRatEmb := by
  ext y
  simp only [Finset.mem_add, Finset.mem_map, intToRatEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨c, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨(a : ℚ), ⟨a, ha, rfl⟩, (b : ℚ), ⟨b, hb, rfl⟩, by push_cast; rfl⟩

private lemma map_intToRat_mul (A : Finset ℤ) :
    A.map intToRatEmb * A.map intToRatEmb = (A * A).map intToRatEmb := by
  ext y
  simp only [Finset.mem_mul, Finset.mem_map, intToRatEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨c, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨(a : ℚ), ⟨a, ha, rfl⟩, (b : ℚ), ⟨b, hb, rfl⟩, by push_cast; rfl⟩

/-- `ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms` implies
`FC.Erdos52.erdos_52_statement` (Erdős Problem #52 / the Erdős–Szemerédi sum-product conjecture
over `ℤ`). -/
theorem fc_erdos_52_of_manyTerms (hMany : ManyTerms) : FC.Erdos52.erdos_52_statement := by
  intro ε hε0 hε1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε0
  let K : ℕ := AbcStatement.tower 9 (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + 1 + 1)
  let C : ℝ := 1 / ((K : ℝ) + 1)
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hC_pos : 0 < C := one_div_pos.mpr hK1_pos
  refine ⟨C, hC_pos, ?_⟩
  intro A
  by_cases hA : A.Nonempty
  · let AQ : Finset ℚ := A.map intToRatEmb
    have hAQ : AQ.Nonempty := hA.map
    have hfin : Module.finrank ℚ ℚ ≤ 1 := by
      rw [Module.finrank_self]
    have hspec := hMany 2 1 n (by decide) ℚ hfin AQ hAQ
    change (AQ.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤
        (K : ℝ) * max ((sums 2 AQ).card : ℝ) ((prods 2 AQ).card : ℝ) at hspec
    rw [sums_two_eq_add, prods_two_eq_mul, map_intToRat_add, map_intToRat_mul,
      Finset.card_map, Finset.card_map, Finset.card_map] at hspec
    have hcard_ge_one : (1 : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast hA.card_pos
    have hexp_le : (2 : ℝ) - ε ≤ (2 : ℝ) - 1 / ((n : ℝ) + 1) := by linarith
    have hrpow_le : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hcard_ge_one hexp_le
    have hmax_nonneg : (0 : ℝ) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) := by positivity
    have hK_le : (K : ℝ) * max ((A + A).card : ℝ) ((A * A).card : ℝ) ≤
        ((K : ℝ) + 1) * max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
      nlinarith
    have hchain : (A.card : ℝ) ^ (2 - ε) ≤
        ((K : ℝ) + 1) * max ((A + A).card : ℝ) ((A * A).card : ℝ) :=
      hrpow_le.trans (hspec.trans hK_le)
    have hdiv : C * (A.card : ℝ) ^ (2 - ε) ≤
        max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
      dsimp only [C]
      rw [one_div_mul_eq_div, div_le_iff₀' hK1_pos]
      exact hchain
    have hmax_cast : ((max (A + A).card (A * A).card : ℕ) : ℝ) =
        max ((A + A).card : ℝ) ((A * A).card : ℝ) := by push_cast; rfl
    simpa only [hmax_cast, ge_iff_le] using hdiv
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    have h2ε : (2 : ℝ) - ε ≠ 0 := by linarith
    simp [Real.zero_rpow h2ε]

/-- `ErdosSzemeredi.Statement` implies `FC.Erdos52.erdos_52_statement`. -/
theorem fc_erdos_52_of_alpoge (h : ErdosSzemeredi.Statement) :
    FC.Erdos52.erdos_52_statement :=
  fc_erdos_52_of_manyTerms h.2

end ErdosSzemerediBridge

#print axioms ErdosSzemerediBridge.fc_erdos_52_of_manyTerms
#print axioms ErdosSzemerediBridge.fc_erdos_52_of_alpoge
