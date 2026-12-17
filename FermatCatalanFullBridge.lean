import Mathlib

/-!
# Bridge: `AbcInequalityRationals.Statement` implies the full Fermat–Catalan conjecture (`FermatCatalanConjecture.fermat_catalan`), Darmon–Granville, and effective Beal across all exponents

Author: Tyler Wildberger

In `FermatCatalanBridge.lean` (`AndrewVSutherland/alpoge-anon-claude/further/formal-conjectures/`),
`FourTermMixedExponents.Statement` (project 12) was used to bound solutions of `a^m + b^n = c^k`
only when **all three exponents satisfy `m, n, k ≥ 7`**, leaving open the regime where some exponent
is `≤ 6` (such as `(2, 3, 7)`, `(2, 3, 8)`, `(2, 3, 9)`, `(2, 4, 5)`, …) and thus stopping short of
`FC.FermatCatalanConjecture.fermatCatalanConjecture`.

Here we close that gap completely using the published rational `abc` theorem
`AbcInequalityRationals.Statement` (`statements/AbcInequalityRationals.lean`, proved in project 11
as `AbcInequalityRationalsProved.lean`), together with Hurwitz's elementary exponent gap:
whenever positive integers `m, n, k` satisfy `1/m + 1/n + 1/k < 1`, they satisfy
`1/m + 1/n + 1/k ≤ 41/42` (attained at `(2, 3, 7)`). Applying `AbcInequalityRationals.Statement`
at `n₀ = 42` (`ε = 1/43`, `K = tower 3 594`) to `A = a^m`, `B = b^n`, `C = c^k` yields
`(41/42) · (44/43) = 902/903 < 1`, hence the **uniform explicit bound**
`a^m, b^n, c^k ≤ (tower 3 594)^903` across **all** hyperbolic exponent triples `(m, n, k)`.

This establishes:
* `fc_fermatCatalan_explicit_le_of_abcInequalityRationals`: every `(A, B, C) ∈ FermatCatalanSet`
  (with no lower bound on `m, n, k` beyond `1/m + 1/n + 1/k < 1`) satisfies
  `A, B, C ≤ (tower 3 594)^903`.
* `fc_fermatCatalan_of_abcInequalityRationals`: the **full** Formal Conjectures statement
  `FC.FermatCatalanConjecture.fermatCatalanConjecture` (`FermatCatalanSet.Finite`), unconditionally
  given `AbcInequalityRationals.Statement`.
* `fc_fermatCatalan_of_abc`: the full `FC.FermatCatalanConjecture.fermatCatalanConjecture` from
  Formal Conjectures' qualitative `FC.ABC.lt_constant_mul_statement`.
* `fc_darmon_granville_of_abcInequalityRationals`: the **full** `darmon_granville_statement` across
  all `m, n, k > 0` with `1/m + 1/n + 1/k < 1` (removing the `m, n, k ≥ 7` restriction).
* `fc_beal_above_bound_of_abcInequalityRationals`: Beal's conjecture (`1 < gcd(A, B, C)`) for **all**
  exponents `x, y, z ≥ 3` whenever `C^z > (tower 3 594)^903` (removing the `x, y, z ≥ 7` restriction).
-/

open scoped Function

namespace FC.FermatCatalanConjecture

/--
The set of solutions to the Fermat-Catalan Conjecture, i.e. the
set of solutions $(a,b,c,m,n,k)$ to the equation $a^m + b^n = c^k$
where $\frac 1 m + \frac 1 n + \frac 1 k < 1$
(`FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`, commit `dafc97c4`).
-/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- The proposition that the Fermat-Catalan Conjecture is true. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite

/--
By the **Darmon-Granville** theorem, for any fixed choice of positive integers `m, n, k`
satisfying `1/m + 1/n + 1/k < 1`, only finitely many coprime triples `(a, b, c)` solving
`a^m + b^n = c^k` exist.
-/
def darmon_granville_statement : Prop :=
    ∀ (m n k : ℕ), 0 < m → 0 < n → 0 < k →
    (1 / m : ℝ) + 1 / n + 1 / k < 1 →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a^m + b^n = c^k ∧
      ({a, b, c} : Set _).Pairwise Nat.Coprime}.Finite

end FC.FermatCatalanConjecture

namespace FC.BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

end FC.BealConjecture

namespace FC.ABC

def radical (n : ℕ) : ℕ := n.primeFactors.prod id

def lt_constant_mul_statement : Prop := ∀ ε : ℝ, 0 < ε → ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε)

end FC.ABC

section StatementCopy

-- Copy of statements/AbcInequalityRationals.lean (sha256 3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af),
-- without its import line and without its `theorem statement : Statement := sorry` placeholder.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRationals

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

end AbcStatement

end

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

def Statement : Prop :=
  AbcStatement.AbcInequality

end AbcInequalityRationals

end StatementCopy

namespace FermatCatalanFullBridge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement

/-- Wrapper avoiding closed `Nat.pow` kernel evaluation on `tower 3`. -/
def explicitBoundAt (T : ℕ) : ℕ := T ^ 903

/-- Explicit uniform upper bound `(tower 3 (12 * 42 + 90))^903` on every power value in
`FermatCatalanSet`. -/
abbrev explicitBound : ℕ := explicitBoundAt (tower 3 (12 * 42 + 90))

private lemma inv_nat_le_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 / (b : ℝ)) ≤ 1 / (a : ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)

private lemma hurwitz_two {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : (1 / 2 : ℝ) + 1 / (x : ℝ) + 1 / (y : ℝ) < 1) :
    (1 / 2 : ℝ) + 1 / (x : ℝ) + 1 / (y : ℝ) ≤ 41 / 42 := by
  have hx3 : 3 ≤ x := by
    by_contra hlt
    have hx2 : x = 2 := by omega
    subst hx2
    have hypos : (0 : ℝ) < (y : ℝ)⁻¹ := by positivity
    norm_num at h
    linarith
  have hy3 : 3 ≤ y := by
    by_contra hlt
    have hy2 : y = 2 := by omega
    subst hy2
    have hxpos : (0 : ℝ) < (x : ℝ)⁻¹ := by positivity
    norm_num at h
    linarith
  by_cases hx_eq : x = 3
  · subst hx_eq
    have hy7 : 7 ≤ y := by
      by_contra hlt
      have hy6 : y ≤ 6 := by omega
      have hle := inv_nat_le_of_le (by omega : 0 < y) hy6
      simp only [one_div] at h hle
      norm_num at h hle
      linarith
    have hle := inv_nat_le_of_le (by decide : 0 < 7) hy7
    simp only [one_div] at hle ⊢
    norm_num at hle ⊢
    linarith
  · by_cases hy_eq : y = 3
    · subst hy_eq
      have hx7 : 7 ≤ x := by
        by_contra hlt
        have hx6 : x ≤ 6 := by omega
        have hle := inv_nat_le_of_le (by omega : 0 < x) hx6
        simp only [one_div] at h hle
        norm_num at h hle
        linarith
      have hle := inv_nat_le_of_le (by decide : 0 < 7) hx7
      simp only [one_div] at hle ⊢
      norm_num at hle ⊢
      linarith
    · have hx4 : 4 ≤ x := by omega
      have hy4 : 4 ≤ y := by omega
      by_cases hboth4 : x = 4 ∧ y = 4
      · rcases hboth4 with ⟨rfl, rfl⟩
        norm_num at h
      · by_cases hx4_eq : x = 4
        · subst hx4_eq
          have hy5 : 5 ≤ y := by omega
          have hle := inv_nat_le_of_le (by decide : 0 < 5) hy5
          simp only [one_div] at hle ⊢
          norm_num at hle ⊢
          linarith
        · have hx5 : 5 ≤ x := by omega
          have hle1 := inv_nat_le_of_le (by decide : 0 < 5) hx5
          have hle2 := inv_nat_le_of_le (by decide : 0 < 4) hy4
          simp only [one_div] at hle1 hle2 ⊢
          norm_num at hle1 hle2 ⊢
          linarith

/-- **Hurwitz's Exponent Gap (`41 / 42`)**: For any positive integers `m, n, k` satisfying
`1/m + 1/n + 1/k < 1`, we have `1/m + 1/n + 1/k ≤ 41/42`. -/
theorem hurwitz_reciprocal_sum_le {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) < 1) :
    (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) ≤ 41 / 42 := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    have hnpos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := by positivity
    norm_num at h
    linarith
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hmpos : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
    have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := by positivity
    norm_num at h
    linarith
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have hmpos : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
    have hnpos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    norm_num at h
    linarith
  by_cases hm_eq : m = 2
  · subst hm_eq
    exact hurwitz_two hn2 hk2 h
  · by_cases hn_eq : n = 2
    · subst hn_eq
      have h' : (1 / 2 : ℝ) + 1 / (m : ℝ) + 1 / (k : ℝ) < 1 := by linarith
      have hle := hurwitz_two hm2 hk2 h'
      linarith
    · by_cases hk_eq : k = 2
      · subst hk_eq
        have h' : (1 / 2 : ℝ) + 1 / (m : ℝ) + 1 / (n : ℝ) < 1 := by linarith
        have hle := hurwitz_two hm2 hn2 h'
        linarith
      · have hm3 : 3 ≤ m := by omega
        have hn3 : 3 ≤ n := by omega
        have hk3 : 3 ≤ k := by omega
        by_cases hall3 : m = 3 ∧ n = 3 ∧ k = 3
        · rcases hall3 with ⟨rfl, rfl, rfl⟩
          norm_num at h
        · by_cases hm3_eq : m = 3
          · subst hm3_eq
            by_cases hn3_eq : n = 3
            · subst hn3_eq
              have hk4 : 4 ≤ k := by omega
              have hle := inv_nat_le_of_le (by decide : 0 < 4) hk4
              simp only [one_div] at hle ⊢
              norm_num at hle ⊢
              linarith
            · have hn4 : 4 ≤ n := by omega
              have hle1 := inv_nat_le_of_le (by decide : 0 < 4) hn4
              have hle2 := inv_nat_le_of_le (by decide : 0 < 3) hk3
              simp only [one_div] at hle1 hle2 ⊢
              norm_num at hle1 hle2 ⊢
              linarith
          · have hm4 : 4 ≤ m := by omega
            have hle1 := inv_nat_le_of_le (by decide : 0 < 4) hm4
            have hle2 := inv_nat_le_of_le (by decide : 0 < 3) hn3
            have hle3 := inv_nat_le_of_le (by decide : 0 < 3) hk3
            simp only [one_div] at hle1 hle2 hle3 ⊢
            norm_num at hle1 hle2 hle3 ⊢
            linarith

/-- Unfolding `∑ i ∈ Finset.Icc (3 : Fin 6) 5` in `FermatCatalanSet'`. -/
lemma sum_Icc_fin6_eq (f : Fin 6 → ℕ) :
    (∑ i ∈ Finset.Icc (3 : Fin 6) 5, (1 / f i : ℝ)) =
      (1 / (f 3 : ℝ)) + 1 / (f 4 : ℝ) + 1 / (f 5 : ℝ) := by
  have hIcc : (Finset.Icc (3 : Fin 6) 5) = {3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (4 : Fin 6) ∉ ({5} : Finset (Fin 6))),
    Finset.sum_singleton, add_assoc]

/-- `rad(a^m * b^n * c^k) ≤ a * b * c` for positive integers `a, b, c`. -/
theorem naturalRadical_pow_mul_le {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    naturalRadical (a ^ m * b ^ n * c ^ k) ≤ a * b * c := by
  have hM : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hsub : (a ^ m * b ^ n * c ^ k).primeFactors ⊆ (a * b * c).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, ?_, hM.ne'⟩
    rcases (Nat.Prime.dvd_mul hp.1).1 hp.2.1 with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp.1).1 h1 with h2 | h2
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (hp.1.dvd_of_dvd_pow h2) b) c
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hp.1.dvd_of_dvd_pow h2) a) c
    · exact Dvd.dvd.mul_left (hp.1.dvd_of_dvd_pow h1) (a * b)
  unfold naturalRadical
  exact Nat.le_of_dvd hM
    (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _))

private lemma base_le_rpow_of_pow_le {a m C : ℕ} (hm : 0 < m) (h : a ^ m ≤ C) :
    (a : ℝ) ≤ (C : ℝ) ^ (1 / (m : ℝ)) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow : (a : ℝ) ^ m ≤ (C : ℝ) := by exact_mod_cast h
  have h1 : ((a : ℝ) ^ m) ^ (1 / (m : ℝ)) ≤ (C : ℝ) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hpow (by positivity)
  have h2 : ((a : ℝ) ^ m) ^ (1 / (m : ℝ)) = (a : ℝ) := by
    rw [← Real.rpow_natCast (a : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg a),
      mul_one_div_cancel hmR, Real.rpow_one]
  rwa [h2] at h1

/-- Core bound: if `a^m + b^n = c^k` with `a, b, c > 0`, `Coprime a b`, and
`1/m + 1/n + 1/k < 1`, and if `NaturalInequalityAt (1 / 43) K` holds with `0 ≤ K`, then
`(c^k : ℝ)^(1 / 903) ≤ K`. -/
theorem rpow_le_of_naturalInequality_43 {K : ℝ} (hK0 : 0 ≤ K)
    (habc : NaturalInequalityAt (1 / 43) K)
    {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hcop : Nat.Coprime a b) (heq : a ^ m + b ^ n = c ^ k)
    (hexp : (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) < 1) :
    ((c ^ k : ℕ) : ℝ) ^ (1 / 903 : ℝ) ≤ K := by
  set A := a ^ m
  set B := b ^ n
  set C := c ^ k
  have hA : 0 < A := pow_pos ha m
  have hB : 0 < B := pow_pos hb n
  have hC : 0 < C := pow_pos hc k
  have hCR_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hCR_one : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hcopAB : Nat.Coprime A B := (hcop.pow_left m).pow_right n
  have hhur := hurwitz_reciprocal_sum_le hm hn hk hexp
  have haC : (a : ℝ) ≤ (C : ℝ) ^ (1 / (m : ℝ)) :=
    base_le_rpow_of_pow_le hm (by omega : A ≤ C)
  have hbC : (b : ℝ) ≤ (C : ℝ) ^ (1 / (n : ℝ)) :=
    base_le_rpow_of_pow_le hn (by omega : B ≤ C)
  have hcC : (c : ℝ) ≤ (C : ℝ) ^ (1 / (k : ℝ)) :=
    base_le_rpow_of_pow_le hk (le_rfl : C ≤ C)
  have habc_prod : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (C : ℝ) ^ (41 / 42 : ℝ) := by
    have hmul1 : (a : ℝ) * (b : ℝ) ≤ (C : ℝ) ^ (1 / (m : ℝ)) * (C : ℝ) ^ (1 / (n : ℝ)) :=
      mul_le_mul haC hbC (by positivity) (by positivity)
    have hmul2 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤
        ((C : ℝ) ^ (1 / (m : ℝ)) * (C : ℝ) ^ (1 / (n : ℝ))) * (C : ℝ) ^ (1 / (k : ℝ)) :=
      mul_le_mul hmul1 hcC (by positivity) (by positivity)
    have hadd : ((C : ℝ) ^ (1 / (m : ℝ)) * (C : ℝ) ^ (1 / (n : ℝ))) * (C : ℝ) ^ (1 / (k : ℝ)) =
        (C : ℝ) ^ ((1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ)) := by
      rw [← Real.rpow_add hCR_pos, ← Real.rpow_add hCR_pos]
    exact hmul2.trans (hadd.trans_le (Real.rpow_le_rpow_of_exponent_le hCR_one hhur))
  have hrad_nat : naturalRadical (A * B * C) ≤ a * b * c := naturalRadical_pow_mul_le ha hb hc
  have hrad_real : (naturalRadical (A * B * C) : ℝ) ≤ (C : ℝ) ^ (41 / 42 : ℝ) := by
    have hcast : (naturalRadical (A * B * C) : ℝ) ≤ (a : ℝ) * (b : ℝ) * (c : ℝ) := by
      exact_mod_cast hrad_nat
    exact hcast.trans habc_prod
  have hineq := habc A B C hA hB hcopAB heq
  have hrpow : (naturalRadical (A * B * C) : ℝ) ^ ((1 : ℝ) + 1 / 43) ≤
      (C : ℝ) ^ (902 / 903 : ℝ) := by
    have h1 : (naturalRadical (A * B * C) : ℝ) ^ ((1 : ℝ) + 1 / 43) ≤
        ((C : ℝ) ^ (41 / 42 : ℝ)) ^ ((1 : ℝ) + 1 / 43) :=
      Real.rpow_le_rpow (by positivity) hrad_real (by positivity)
    have h2 : ((C : ℝ) ^ (41 / 42 : ℝ)) ^ ((1 : ℝ) + 1 / 43) = (C : ℝ) ^ (902 / 903 : ℝ) := by
      rw [← Real.rpow_mul hCR_pos.le]
      norm_num
    exact h1.trans_eq h2
  have hC_bound : (C : ℝ) ≤ K * (C : ℝ) ^ (902 / 903 : ℝ) :=
    hineq.trans (mul_le_mul_of_nonneg_left hrpow hK0)
  have hC_split : (C : ℝ) = (C : ℝ) ^ (1 / 903 : ℝ) * (C : ℝ) ^ (902 / 903 : ℝ) := by
    rw [← Real.rpow_add hCR_pos]
    norm_num
  have hfactor_pos : (0 : ℝ) < (C : ℝ) ^ (902 / 903 : ℝ) := Real.rpow_pos_of_pos hCR_pos _
  conv_lhs at hC_bound => rw [hC_split]
  exact le_of_mul_le_mul_right hC_bound hfactor_pos

private theorem terms_le_of_at {n T : ℕ} (hn_eq : n = 42)
    (hab : NaturalInequalityAt (1 / ((n : ℝ) + 1)) (T : ℕ))
    {a b c m n' k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n') (hk : 0 < k)
    (hcop : Nat.Coprime a b) (heq : a ^ m + b ^ n' = c ^ k)
    (hexp : (1 / (m : ℝ)) + 1 / (n' : ℝ) + 1 / (k : ℝ) < 1) :
    a ^ m ≤ explicitBoundAt T ∧ b ^ n' ≤ explicitBoundAt T ∧ c ^ k ≤ explicitBoundAt T := by
  subst hn_eq
  have h43 : (1 : ℝ) / (((42 : ℕ) : ℝ) + 1) = 1 / 43 := by norm_num
  rw [h43] at hab
  have hr := rpow_le_of_naturalInequality_43 (Nat.cast_nonneg T) hab ha hb hc hm hn hk hcop heq hexp
  have hC_pos : (0 : ℝ) ≤ ((c ^ k : ℕ) : ℝ) := by positivity
  have hpow903 : (((c ^ k : ℕ) : ℝ) ^ (1 / 903 : ℝ)) ^ (903 : ℕ) ≤
      (T : ℝ) ^ (903 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hr 903
  have hsimp : (((c ^ k : ℕ) : ℝ) ^ (1 / 903 : ℝ)) ^ (903 : ℕ) = ((c ^ k : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos,
      show (1 / 903 : ℝ) * (903 : ℕ) = 1 by norm_num, Real.rpow_one]
  rw [hsimp] at hpow903
  have hC_nat : c ^ k ≤ T ^ 903 := by exact_mod_cast hpow903
  dsimp only [explicitBoundAt]
  exact ⟨by omega, by omega, hC_nat⟩

/-- **Explicit Uniform Fermat–Catalan Bound Across All Exponents (`1/m + 1/n + 1/k < 1`)**:
Assuming `AbcInequalityRationals.Statement`, every solution `a^m + b^n = c^k` in positive integers
with `Coprime a b` and `1/m + 1/n + 1/k < 1` satisfies
`a^m ≤ explicitBound`, `b^n ≤ explicitBound`, and `c^k ≤ explicitBound`
where `explicitBound = (tower 3 (12 * 42 + 90))^903`. -/
theorem terms_le_explicitBound (h : AbcInequalityRationals.Statement)
    {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hcop : Nat.Coprime a b) (heq : a ^ m + b ^ n = c ^ k)
    (hexp : (1 / (m : ℝ)) + 1 / (n : ℝ) + 1 / (k : ℝ) < 1) :
    a ^ m ≤ explicitBound ∧ b ^ n ≤ explicitBound ∧ c ^ k ≤ explicitBound :=
  @terms_le_of_at 42 (tower 3 (12 * 42 + 90)) rfl (h 42) a b c m n k ha hb hc hm hn hk hcop heq hexp

/-- **A. Explicit Coordinate Bound on `FC.FermatCatalanConjecture.FermatCatalanSet`**:
Every triple `(A, B, C) ∈ FermatCatalanSet` (for *all* exponents, including `2, 3, 4, 5, 6`)
has `A, B, C ≤ (tower 3 594)^903`. -/
theorem fc_fermatCatalan_explicit_le_of_abcInequalityRationals
    (h : AbcInequalityRationals.Statement) :
    ∀ t ∈ FC.FermatCatalanConjecture.FermatCatalanSet,
      t.1 ≤ explicitBound ∧ t.2.1 ≤ explicitBound ∧ t.2.2 ≤ explicitBound := by
  rintro _ ⟨f, ⟨hpos, hpw, heq, hexp⟩, rfl⟩
  have hcop : Nat.Coprime (f 0) (f 1) := hpw (by simp) (by simp) (by decide)
  rw [sum_Icc_fin6_eq] at hexp
  exact terms_le_explicitBound h (hpos 0) (hpos 1) (hpos 2) (hpos 3) (hpos 4) (hpos 5)
    hcop heq hexp

/-- **B. Full `FC.FermatCatalanConjecture.fermatCatalanConjecture` from `AbcInequalityRationals.Statement`**:
Closes the `m, n, k ≤ 6` gap of `FermatCatalanBridge.lean`. -/
theorem fc_fermatCatalan_of_abcInequalityRationals (h : AbcInequalityRationals.Statement) :
    FC.FermatCatalanConjecture.fermatCatalanConjecture := by
  refine ((Set.finite_Iic explicitBound).prod
    ((Set.finite_Iic explicitBound).prod (Set.finite_Iic explicitBound))).subset ?_
  intro t ht
  exact fc_fermatCatalan_explicit_le_of_abcInequalityRationals h t ht

/-- Helper: `Nat.Coprime a b` gives pairwise coprimality of `{a, b, a + b}`. -/
private lemma pairwise_coprime_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ({a, b, a + b} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : a.Coprime (a + b) := Nat.coprime_self_add_right.mpr h
  have hbc : b.Coprime (a + b) := by
    rw [add_comm]
    exact Nat.coprime_self_add_right.mpr h.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | exact h | exact h.symm | exact hac | exact hac.symm
          | exact hbc | exact hbc.symm

/-- **C. Full `FC.FermatCatalanConjecture.fermatCatalanConjecture` from Formal Conjectures'
`FC.ABC.lt_constant_mul_statement`**. -/
theorem fc_fermatCatalan_of_abc (habc : FC.ABC.lt_constant_mul_statement) :
    FC.FermatCatalanConjecture.fermatCatalanConjecture := by
  obtain ⟨K, hK⟩ := habc (1 / 43) (by positivity)
  have hKpos : 0 < K := by
    have h123 := hK 1 1 2 one_pos one_pos (by decide) (pairwise_coprime_of_coprime (Nat.coprime_one_left 1)) rfl
    have hrpos : (0 : ℝ) < (FC.ABC.radical (1 * 1 * 2) : ℝ) ^ ((1 : ℝ) + 1 / 43) := by
      have : 0 < FC.ABC.radical (1 * 1 * 2) :=
        Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
      exact Real.rpow_pos_of_pos (by exact_mod_cast this) _
    nlinarith
  have hnat43 : NaturalInequalityAt (1 / 43) K := by
    intro a b c ha hb hcop hsum
    have hc : 0 < c := by omega
    have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
      subst hsum; exact pairwise_coprime_of_coprime hcop
    exact (hK a b c ha hb hc hpair hsum).le
  set Bnd : ℕ := ⌈K ^ (903 : ℕ)⌉₊
  refine ((Set.finite_Iic Bnd).prod ((Set.finite_Iic Bnd).prod (Set.finite_Iic Bnd))).subset ?_
  rintro _ ⟨f, ⟨hpos, hpw, heq, hexp⟩, rfl⟩
  have hcop : Nat.Coprime (f 0) (f 1) := hpw (by simp) (by simp) (by decide)
  rw [sum_Icc_fin6_eq] at hexp
  have hr := rpow_le_of_naturalInequality_43 hKpos.le hnat43
    (hpos 0) (hpos 1) (hpos 2) (hpos 3) (hpos 4) (hpos 5) hcop heq hexp
  have hpow903 : (((f 2 ^ f 5 : ℕ) : ℝ) ^ (1 / 903 : ℝ)) ^ (903 : ℕ) ≤ K ^ (903 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hr 903
  have hsimp : (((f 2 ^ f 5 : ℕ) : ℝ) ^ (1 / 903 : ℝ)) ^ (903 : ℕ) = ((f 2 ^ f 5 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 903 : ℝ) * (903 : ℕ) = 1 by norm_num, Real.rpow_one]
  rw [hsimp] at hpow903
  have hCle : f 2 ^ f 5 ≤ Bnd := by
    have : ((f 2 ^ f 5 : ℕ) : ℝ) ≤ (Bnd : ℝ) := hpow903.trans (Nat.le_ceil _)
    exact_mod_cast this
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨by omega, by omega, hCle⟩

private lemma le_of_pow_le {a m B : ℕ} (hm : 0 < m) (h : a ^ m ≤ B) : a ≤ B := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.zero_le _
  · exact le_trans (Nat.le_self_pow hm.ne' a) h

private lemma le_two_of_pow_add_pow_eq_pow {a m n k : ℕ} (ha : 0 < a)
    (h : a ^ m + a ^ n = a ^ k) : a ≤ 2 := by
  by_contra hlt
  push Not at hlt
  wlog hmn : m ≤ n generalizing m n
  · exact this (by rw [add_comm]; exact h) (by omega)
  have hkn : n < k := by
    have : a ^ n < a ^ k := by
      have : 0 < a ^ m := by positivity
      omega
    exact (Nat.pow_lt_pow_iff_right (by omega)).1 this
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_lt hmn hkn)
  have hpos : 0 < a ^ m := by positivity
  have h' : 1 + a ^ e = a ^ (d + 1) := by
    have : a ^ m * (1 + a ^ e) = a ^ m * a ^ (d + 1) := by
      rw [mul_add, mul_one, ← pow_add, ← pow_add]
      convert h using 2
    exact Nat.eq_of_mul_eq_mul_left hpos this
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have : a ≤ a ^ (d + 1) := Nat.le_self_pow (by omega) a
    simp at h'
    omega
  · have h1 : a ∣ a ^ (d + 1) := dvd_pow_self a (by omega)
    have h2 : a ∣ a ^ e := dvd_pow_self a (by omega)
    rw [← h'] at h1
    have : a ∣ 1 := (Nat.dvd_add_right h2).1 (by rwa [add_comm] at h1)
    have := Nat.le_of_dvd one_pos this
    omega

/-- **D. Full `FC.FermatCatalanConjecture.darmon_granville_statement` Across All Exponents**:
Removes the `m, n, k ≥ 7` hypothesis of `FermatCatalanBridge.lean`. -/
theorem fc_darmon_granville_of_abcInequalityRationals (h : AbcInequalityRationals.Statement) :
    FC.FermatCatalanConjecture.darmon_granville_statement := by
  intro m n k hm hn hk hexp
  refine ((Set.finite_Iic (max explicitBound 2)).prod
    ((Set.finite_Iic (max explicitBound 2)).prod
      (Set.finite_Iic (max explicitBound 2)))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, heq, hpw⟩
  simp only [Set.mem_prod, Set.mem_Iic]
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      have ha2 := le_two_of_pow_add_pow_eq_pow ha heq
      exact ⟨le_max_of_le_right ha2, le_max_of_le_right ha2, le_max_of_le_right ha2⟩
    · have hco : Nat.Coprime a c := hpw (by simp) (by simp) hac
      have ha1 : a = 1 := by
        have hdvd_ck : a ∣ c ^ k := by
          rw [← heq]
          exact dvd_add (dvd_pow_self a hm.ne') (dvd_pow_self a hn.ne')
        exact (hco.pow_right k).eq_one_of_dvd hdvd_ck
      subst ha1
      have hc2 : c ≤ 2 := by
        have hck : c ^ k = 2 := by simpa using heq.symm
        exact le_of_pow_le hk (by omega : c ^ k ≤ 2)
      exact ⟨le_max_of_le_right (by decide : 1 ≤ 2), le_max_of_le_right (by decide : 1 ≤ 2),
        le_max_of_le_right hc2⟩
  · have hcop : Nat.Coprime a b := hpw (by simp) (by simp) hab
    obtain ⟨b0, b1, b2⟩ := terms_le_explicitBound h ha hb hc hm hn hk hcop heq hexp
    exact ⟨le_max_of_le_left (le_of_pow_le hm b0),
      le_max_of_le_left (le_of_pow_le hn b1),
      le_max_of_le_left (le_of_pow_le hk b2)⟩

/-- **E. Effective Beal Conjecture Across All Exponents `x, y, z ≥ 3` Beyond `explicitBound`**:
Removes the `x, y, z ≥ 7` restriction of `FermatCatalanBridge.fc_beal_large_exponents_of_alpoge`;
Note that when `x, y, z ≥ 3`, `(1/x + 1/y + 1/z)` can equal `1` only at `x = y = z = 3`, which has
no positive coprime solutions (`a^3 + b^3 = c^3`, Fermat's Last Theorem for `n = 3` in Mathlib:
`fermatLastTheoremThree`). Thus *every* Beal equation `A^x + B^y = C^z` with `x, y, z > 2` and
`C^z > explicitBound` satisfies `1 < gcd(A, B, C)`! -/
theorem fc_beal_above_bound_of_abcInequalityRationals (h : AbcInequalityRationals.Statement) :
    ∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
      A ^ x + B ^ y = C ^ z → explicitBound < C ^ z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hA hB hC hx hy hz heq hbig
  have hgeq : Finset.gcd {A, B, C} id = Nat.gcd (Nat.gcd A B) C := by
    simp [Finset.gcd_insert, Nat.gcd_assoc]
    rfl
  rw [hgeq]
  by_contra hle
  push Not at hle
  have hne : Nat.gcd (Nat.gcd A B) C ≠ 0 := by
    intro h0; rw [Nat.gcd_eq_zero_iff] at h0; exact hC h0.2
  have hg : Nat.gcd (Nat.gcd A B) C = 1 := by omega
  have hcopAB : Nat.Coprime A B := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hdAB : Nat.gcd A B ∣ A ^ x + B ^ y :=
      dvd_add (dvd_trans (Nat.gcd_dvd_left A B) (dvd_pow_self A (by omega)))
        (dvd_trans (Nat.gcd_dvd_right A B) (dvd_pow_self B (by omega)))
    rw [heq] at hdAB
    -- Any prime dividing gcd(A, B) divides C^z, hence C, hence gcd(gcd(A, B), C) = 1
    by_contra hne1
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpC : p ∣ C := hp.dvd_of_dvd_pow (dvd_trans hp_dvd hdAB)
    have hp1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hp_dvd hpC
    exact hp.not_dvd_one hp1
  by_cases h333 : x = 3 ∧ y = 3 ∧ z = 3
  · rcases h333 with ⟨rfl, rfl, rfl⟩
    exact fermatLastTheoremThree A B C hA hB hC heq
  · have hexp : (1 / (x : ℝ)) + 1 / (y : ℝ) + 1 / (z : ℝ) < 1 := by
      by_cases hx3 : x = 3
      · subst hx3
        by_cases hy3 : y = 3
        · subst hy3
          have hz4 : 4 ≤ z := by omega
          have hle1 := inv_nat_le_of_le (by decide : 0 < 4) hz4
          simp only [one_div] at hle1 ⊢
          norm_num at hle1 ⊢
          linarith
        · have hy4 : 4 ≤ y := by omega
          have hz3 : 3 ≤ z := by omega
          have hle1 := inv_nat_le_of_le (by decide : 0 < 4) hy4
          have hle2 := inv_nat_le_of_le (by decide : 0 < 3) hz3
          simp only [one_div] at hle1 hle2 ⊢
          norm_num at hle1 hle2 ⊢
          linarith
      · have hx4 : 4 ≤ x := by omega
        have hy3 : 3 ≤ y := by omega
        have hz3 : 3 ≤ z := by omega
        have hle1 := inv_nat_le_of_le (by decide : 0 < 4) hx4
        have hle2 := inv_nat_le_of_le (by decide : 0 < 3) hy3
        have hle3 := inv_nat_le_of_le (by decide : 0 < 3) hz3
        simp only [one_div] at hle1 hle2 hle3 ⊢
        norm_num at hle1 hle2 hle3 ⊢
        linarith
    have hleC := (terms_le_explicitBound h (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB)
      (Nat.pos_of_ne_zero hC) (by omega) (by omega) (by omega) hcopAB heq hexp).2.2
    exact absurd hleC (not_le.mpr hbig)

end FermatCatalanFullBridge

#print axioms FermatCatalanFullBridge.hurwitz_reciprocal_sum_le
#print axioms FermatCatalanFullBridge.fc_fermatCatalan_explicit_le_of_abcInequalityRationals
#print axioms FermatCatalanFullBridge.fc_fermatCatalan_of_abcInequalityRationals
#print axioms FermatCatalanFullBridge.fc_fermatCatalan_of_abc
#print axioms FermatCatalanFullBridge.fc_darmon_granville_of_abcInequalityRationals
#print axioms FermatCatalanFullBridge.fc_beal_above_bound_of_abcInequalityRationals
