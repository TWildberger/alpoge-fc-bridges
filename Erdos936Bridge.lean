import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Bridge: `AbcInequalityRationals.Statement` implies all four variants of Erdős Problem #936 (`Erdos936`)

Author: Tyler Wildberger

Bridges the published headline rational `abc` statement `AbcInequalityRationals.Statement`
(`statements/AbcInequalityRationals.lean`, proved in project 11 as
`AbcInequalityRationalsProved.lean` of `AndrewVSutherland/alpoge-anon-claude`) to all four open
powerful-number finiteness theorems in `FormalConjectures/ErdosProblems/936.lean`
(commit `dafc97c4` of `google-deepmind/formal-conjectures`):

* `FC.Erdos936.erdos_936_two_pow_add_one_statement` (`EventuallyNotPowerful (2 ^ · + 1)`)
* `FC.Erdos936.erdos_936_two_pow_sub_one_statement` (`EventuallyNotPowerful (2 ^ · - 1)`)
* `FC.Erdos936.erdos_936_factorial_add_one_statement` (`EventuallyNotPowerful (· ! + 1)`)
* `FC.Erdos936.erdos_936_factorial_sub_one_statement` (`EventuallyNotPowerful (· ! - 1)`)

Method: instantiating `AbcInequalityRationals.Statement` at `n = 1` (`ε = 1/2`,
`K = tower 3 102`) on `(1, X, X + 1)` and `(1, X - 1, X)` and raising `c ≤ K · rad(1 · b · c)^(3/2)`
to the fourth power eliminates fractional powers and yields the unified natural-number bound
`X ≤ K^4 · rad(X)^6` whenever `X ± 1` is positive and powerful (`rad(M)^2 ≤ M ≤ c`). Combining
`rad(2^n) ≤ 2` and the elementary binomial Chebyshev bound `rad(n!) ≤ 4^n` yields explicit
tower-type cutoffs beyond which none of `2^n ± 1` or `n! ± 1` is powerful.
-/

open Filter
open scoped Nat

namespace FC

namespace Nat

/-- A natural number `n` is `k`-full if for every prime factor `p` of `n`, `p^k ∣ n`
(`FormalConjecturesForMathlib/Data/Nat/Full.lean`, commit `dafc97c4`). -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- Powerful (`2`-full) natural numbers (`FormalConjecturesForMathlib/Data/Nat/Full.lean`). -/
abbrev Powerful : ℕ → Prop := Full 2

end Nat

namespace Erdos936

/-- The predicate that `a n` is powerful for only finitely many `n`
(`FormalConjectures/ErdosProblems/936.lean`, commit `dafc97c4`, with dot notation `(a n).Powerful`
expanded to `FC.Nat.Powerful (a n)` as in `PowerfulPartsBridge.lean`). -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop :=
  atTop.Eventually (fun n => ¬ FC.Nat.Powerful (a n))

/-- Is `2^n + 1` powerful for finitely many `n`? -/
def erdos_936_two_pow_add_one_statement : Prop :=
  EventuallyNotPowerful (2 ^ · + 1)

/-- Is `2^n - 1` powerful for finitely many `n`? -/
def erdos_936_two_pow_sub_one_statement : Prop :=
  EventuallyNotPowerful (2 ^ · - 1)

/-- Is `n! + 1` powerful for finitely many `n`? -/
def erdos_936_factorial_add_one_statement : Prop :=
  EventuallyNotPowerful (·! + 1)

/-- Is `n! - 1` powerful for finitely many `n`? -/
def erdos_936_factorial_sub_one_statement : Prop :=
  EventuallyNotPowerful (·! - 1)

end Erdos936

end FC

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

namespace Erdos936Bridge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement
open Filter
open scoped Nat

private lemma naturalRadical_pos (m : ℕ) : 0 < naturalRadical m := by
  unfold naturalRadical
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).pos

private lemma naturalRadical_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    naturalRadical (x * y) ≤ naturalRadical x * naturalRadical y := by
  unfold naturalRadical
  rw [Nat.primeFactors_mul hx hy]
  have hident := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := fun p => p)
  have hinter_pos : 0 < ∏ p ∈ x.primeFactors ∩ y.primeFactors, p := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
  calc ∏ p ∈ x.primeFactors ∪ y.primeFactors, p
      ≤ (∏ p ∈ x.primeFactors ∪ y.primeFactors, p) * ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
        Nat.le_mul_of_pos_right _ hinter_pos
    _ = (∏ p ∈ x.primeFactors, p) * ∏ p ∈ y.primeFactors, p := hident

private lemma prod_dvd_of_pairwise_coprime {S : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (f p).Coprime (f q))
    (hdvd : ∀ p ∈ S, f p ∣ m) : (∏ p ∈ S, f p) ∣ m := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro q hq
      exact hcop a (Finset.mem_cons_self a s) q (Finset.mem_cons.mpr (Or.inr hq))
        (fun h => ha (h ▸ hq))
    · exact hdvd a (Finset.mem_cons_self a s)
    · exact ih (fun p hp q hq => hcop p (Finset.mem_cons.mpr (Or.inr hp)) q
        (Finset.mem_cons.mpr (Or.inr hq)))
        (fun p hp => hdvd p (Finset.mem_cons.mpr (Or.inr hp)))

private lemma naturalRadical_sq_le_of_powerful {m : ℕ} (hm : 0 < m) (hpow : FC.Nat.Powerful m) :
    naturalRadical m ^ 2 ≤ m := by
  have hdvd : (∏ p ∈ m.primeFactors, p ^ 2) ∣ m := by
    apply prod_dvd_of_pairwise_coprime
    · intro p hp q hq hpq
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow 2 2
    · intro p hp
      exact hpow p hp
  have hsq : naturalRadical m ^ 2 = ∏ p ∈ m.primeFactors, p ^ 2 := by
    unfold naturalRadical
    rw [Finset.prod_pow]
  rw [hsq]
  exact Nat.le_of_dvd hm hdvd

private lemma fourth_power_abc_elimination {c R K : ℕ} (hc : 0 < c)
    (habc : (c : ℝ) ≤ (K : ℝ) * (R : ℝ) ^ (1 + 1 / (((1 : ℕ) : ℝ) + 1))) :
    c ^ 4 ≤ K ^ 4 * R ^ 6 := by
  have hexp : (1 + 1 / (((1 : ℕ) : ℝ) + 1)) = (3 : ℝ) / 2 := by norm_num
  rw [hexp] at habc
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := by positivity
  have hRHS0 : (0 : ℝ) ≤ (K : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hsq1 : (c : ℝ) ^ 2 ≤ ((K : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ hc0 habc 2
  have hrpow2 : ((R : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (R : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((R : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hR0]
    norm_num
  have hsq1' : (c : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (R : ℝ) ^ 3 := by
    calc (c : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * ((R : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by linarith [mul_pow (K : ℝ) ((R : ℝ) ^ ((3 : ℝ) / 2)) 2]
      _ = (K : ℝ) ^ 2 * (R : ℝ) ^ 3 := by rw [hrpow2]
  have hc2_0 : (0 : ℝ) ≤ (c : ℝ) ^ 2 := by positivity
  have hsq2 : ((c : ℝ) ^ 2) ^ 2 ≤ ((K : ℝ) ^ 2 * (R : ℝ) ^ 3) ^ 2 :=
    pow_le_pow_left₀ hc2_0 hsq1' 2
  have hreal : ((c ^ 4 : ℕ) : ℝ) ≤ ((K ^ 4 * R ^ 6 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hreal

/-- Master `abc` bound for `X + 1` powerful: `X ≤ K^4 * rad(X)^6` with `K = tower 3 102`. -/
private lemma le_of_add_one_powerful (hAbc : AbcInequalityRationals.Statement)
    {X : ℕ} (hX : 0 < X) (hpow : FC.Nat.Powerful (X + 1)) :
    X ≤ tower 3 (12 * 1 + 90) ^ 4 * naturalRadical X ^ 6 := by
  let K := tower 3 (12 * 1 + 90)
  let c := X + 1
  have hc_pos : 0 < c := Nat.succ_pos X
  have habc := hAbc 1 1 X c zero_lt_one hX (Nat.coprime_one_left X) (Nat.add_comm 1 X)
  have h1mul : 1 * X * c = X * c := by ring
  rw [h1mul] at habc
  have hc4 : c ^ 4 ≤ K ^ 4 * naturalRadical (X * c) ^ 6 :=
    fourth_power_abc_elimination hc_pos habc
  have hrad_mul : naturalRadical (X * c) ≤ naturalRadical X * naturalRadical c :=
    naturalRadical_mul_le (Nat.ne_of_gt hX) (Nat.ne_of_gt hc_pos)
  have hrad6 : naturalRadical (X * c) ^ 6 ≤ naturalRadical X ^ 6 * (naturalRadical c ^ 2) ^ 3 := by
    calc naturalRadical (X * c) ^ 6
        ≤ (naturalRadical X * naturalRadical c) ^ 6 := Nat.pow_le_pow_left hrad_mul 6
      _ = naturalRadical X ^ 6 * (naturalRadical c ^ 2) ^ 3 := by ring
  have hpow_c : naturalRadical c ^ 2 ≤ c := naturalRadical_sq_le_of_powerful hc_pos hpow
  have hpow_c3 : (naturalRadical c ^ 2) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hpow_c 3
  have hchain : c * c ^ 3 ≤ (K ^ 4 * naturalRadical X ^ 6) * c ^ 3 := by
    calc c * c ^ 3 = c ^ 4 := by ring
      _ ≤ K ^ 4 * naturalRadical (X * c) ^ 6 := hc4
      _ ≤ K ^ 4 * (naturalRadical X ^ 6 * (naturalRadical c ^ 2) ^ 3) := Nat.mul_le_mul_left _ hrad6
      _ ≤ K ^ 4 * (naturalRadical X ^ 6 * c ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_c3)
      _ = (K ^ 4 * naturalRadical X ^ 6) * c ^ 3 := by ring
  have hc3_pos : 0 < c ^ 3 := Nat.pow_pos hc_pos
  have hc_le : c ≤ K ^ 4 * naturalRadical X ^ 6 := Nat.le_of_mul_le_mul_right hchain hc3_pos
  exact (Nat.le_succ X).trans hc_le

/-- Master `abc` bound for `X - 1` powerful (`X ≥ 2`): `X ≤ K^4 * rad(X)^6` with `K = tower 3 102`. -/
private lemma le_of_sub_one_powerful (hAbc : AbcInequalityRationals.Statement)
    {X : ℕ} (hX : 2 ≤ X) (hpow : FC.Nat.Powerful (X - 1)) :
    X ≤ tower 3 (12 * 1 + 90) ^ 4 * naturalRadical X ^ 6 := by
  let K := tower 3 (12 * 1 + 90)
  let M := X - 1
  have hM_pos : 0 < M := by omega
  have hX_pos : 0 < X := by omega
  have hsum : 1 + M = X := by omega
  have habc := hAbc 1 1 M X zero_lt_one hM_pos (Nat.coprime_one_left M) hsum
  have h1mul : 1 * M * X = M * X := by ring
  rw [h1mul] at habc
  have hX4 : X ^ 4 ≤ K ^ 4 * naturalRadical (M * X) ^ 6 :=
    fourth_power_abc_elimination hX_pos habc
  have hrad_mul : naturalRadical (M * X) ≤ naturalRadical M * naturalRadical X :=
    naturalRadical_mul_le (Nat.ne_of_gt hM_pos) (Nat.ne_of_gt hX_pos)
  have hrad6 : naturalRadical (M * X) ^ 6 ≤ naturalRadical X ^ 6 * (naturalRadical M ^ 2) ^ 3 := by
    calc naturalRadical (M * X) ^ 6
        ≤ (naturalRadical M * naturalRadical X) ^ 6 := Nat.pow_le_pow_left hrad_mul 6
      _ = naturalRadical X ^ 6 * (naturalRadical M ^ 2) ^ 3 := by ring
  have hpow_M : naturalRadical M ^ 2 ≤ X :=
    (naturalRadical_sq_le_of_powerful hM_pos hpow).trans (Nat.sub_le X 1)
  have hpow_M3 : (naturalRadical M ^ 2) ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hpow_M 3
  have hchain : X * X ^ 3 ≤ (K ^ 4 * naturalRadical X ^ 6) * X ^ 3 := by
    calc X * X ^ 3 = X ^ 4 := by ring
      _ ≤ K ^ 4 * naturalRadical (M * X) ^ 6 := hX4
      _ ≤ K ^ 4 * (naturalRadical X ^ 6 * (naturalRadical M ^ 2) ^ 3) := Nat.mul_le_mul_left _ hrad6
      _ ≤ K ^ 4 * (naturalRadical X ^ 6 * X ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_M3)
      _ = (K ^ 4 * naturalRadical X ^ 6) * X ^ 3 := by ring
  exact Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos hX_pos)

private lemma naturalRadical_two_pow_le (n : ℕ) : naturalRadical (2 ^ n) ≤ 2 := by
  by_cases hn : n = 0
  · subst hn
    simp [naturalRadical]
  · unfold naturalRadical
    have hsub : (2 ^ n).primeFactors ⊆ {2} := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hp2 := hp_prime.dvd_of_dvd_pow hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2
      · exfalso; exact hp_prime.ne_one h1
      · exact Finset.mem_singleton.mpr h2
    calc ∏ p ∈ (2 ^ n).primeFactors, p
        ≤ ∏ p ∈ ({2} : Finset ℕ), p := by
          apply Finset.prod_le_prod_of_subset_of_one_le hsub
          intro p hp _
          rw [Finset.mem_singleton.mp hp]
          decide
      _ = 2 := by simp

private def primorialUpTo (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p

private lemma naturalRadical_factorial_le_primorial (n : ℕ) :
    naturalRadical (n !) ≤ primorialUpTo n := by
  unfold naturalRadical primorialUpTo
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ n := (hp_prime.dvd_factorial).mp hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hp_prime⟩
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_le

private lemma choose_odd_half_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) (m + 1) ≤ 4 ^ m := by
  have hsum := Nat.sum_range_choose (2 * m + 1)
  have hmem1 : m ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
  have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
  have hne : m ≠ m + 1 := by omega
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hmem1
    · rw [Finset.mem_singleton.mp hx2]; exact hmem2
  have hle : ∑ k ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) k ≤
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne, hsum] at hle
  have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have hcs := Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)
    have hsub1 : 2 * m + 1 - (m + 1) = m := by omega
    rw [hsub1] at hcs
    exact hcs
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

private lemma primorialUpTo_le_four_pow : ∀ n : ℕ, primorialUpTo n ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n'
    · decide
    · decide
    · decide
    · set n := n' + 3
      by_cases heven : Even n
      · rcases heven with ⟨m, hm⟩
        have hm2 : 2 ≤ m := by omega
        have hnot_prime : ¬ n.Prime := by
          intro hp
          rcases hp.eq_two_or_odd' with h2 | hodd
          · omega
          · rw [Nat.odd_iff] at hodd
            omega
        have hfilt : (Finset.range (n + 1)).filter Nat.Prime =
            (Finset.range n).filter Nat.Prime := by
          rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right_iff.mpr fun h => (hnot_prime h).elim]
        have heq : primorialUpTo n = primorialUpTo (n - 1) := by
          unfold primorialUpTo
          have hsub1 : n - 1 + 1 = n := by omega
          rw [hsub1, hfilt]
        calc primorialUpTo n = primorialUpTo (n - 1) := heq
          _ ≤ 4 ^ (n - 1) := ih (n - 1) (by omega)
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
      · rw [Nat.not_even_iff_odd] at heven
        rcases heven with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by omega
        let S := (Finset.range (n + 1)).filter Nat.Prime
        let Slo := (Finset.range (m + 2)).filter Nat.Prime
        let Shi := S \ Slo
        have hsub : Slo ⊆ S :=
          Finset.filter_subset_filter _ (Finset.range_mono (by omega))
        have hunion : Slo ∪ Shi = S := Finset.union_sdiff_of_subset hsub
        have hdisj : Disjoint Slo Shi := disjoint_sdiff_self_right
        have hprod : primorialUpTo n = primorialUpTo (m + 1) * ∏ p ∈ Shi, p := by
          change ∏ p ∈ S, p = (∏ p ∈ Slo, p) * ∏ p ∈ Shi, p
          rw [← hunion, Finset.prod_union hdisj]
        have hdvd_choose : (∏ p ∈ Shi, p) ∣ Nat.choose (2 * m + 1) (m + 1) := by
          apply prod_dvd_of_pairwise_coprime
          · intro p hp q hq hpq
            have hp_p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
            have hq_p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
            exact (Nat.coprime_primes hp_p hq_p).mpr hpq
          · intro p hp
            obtain ⟨hpS, hpNot⟩ := Finset.mem_sdiff.mp hp
            obtain ⟨hpRange, hpPrime⟩ := Finset.mem_filter.mp hpS
            have hp_le : p ≤ 2 * m + 1 := by
              have : p < n + 1 := Finset.mem_range.mp hpRange
              omega
            have hp_gt : m + 1 < p :=
              Nat.lt_of_not_ge fun hle =>
                hpNot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpPrime⟩)
            have hdvd_top : p ∣ (2 * m + 1) ! := hpPrime.dvd_factorial.mpr hp_le
            have hndvd_1 : ¬ p ∣ (m + 1) ! := mt hpPrime.dvd_factorial.mp (by omega)
            have hndvd_2 : ¬ p ∣ m ! := mt hpPrime.dvd_factorial.mp (by omega)
            have hid : Nat.choose (2 * m + 1) (m + 1) * (m + 1) ! * m ! = (2 * m + 1) ! := by
              have hsub_eq : 2 * m + 1 - (m + 1) = m := by omega
              simpa [hsub_eq] using Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * m + 1)
            rw [← hid] at hdvd_top
            rcases hpPrime.dvd_mul.mp hdvd_top with hleft | hm_dvd
            · rcases hpPrime.dvd_mul.mp hleft with hch | hm1_dvd
              · exact hch
              · exact (hndvd_1 hm1_dvd).elim
            · exact (hndvd_2 hm_dvd).elim
        have hchoose_pos : 0 < Nat.choose (2 * m + 1) (m + 1) :=
          Nat.choose_pos (by omega)
        have hShi_le : ∏ p ∈ Shi, p ≤ 4 ^ m :=
          (Nat.le_of_dvd hchoose_pos hdvd_choose).trans (choose_odd_half_le_four_pow m)
        have hSlo_le : primorialUpTo (m + 1) ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        calc primorialUpTo n
            = primorialUpTo (m + 1) * ∏ p ∈ Shi, p := hprod
          _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hSlo_le hShi_le
          _ = 4 ^ (2 * m + 1) := by ring
          _ = 4 ^ n := by rw [hm]

private lemma naturalRadical_factorial_le (n : ℕ) : naturalRadical (n !) ≤ 4 ^ n :=
  (naturalRadical_factorial_le_primorial n).trans (primorialUpTo_le_four_pow n)

private lemma factorial_beats_geometric (A D : ℕ) (hD : 0 < D) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * D ^ n < n ! := by
  let m : ℕ := 2 * D
  let K₀ : ℕ := A * D ^ m + 1
  refine ⟨m + K₀, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := Nat.exists_eq_add_of_le (by omega : m ≤ n)
  have hk_ge : K₀ ≤ k := by omega
  have hstep : ∀ j : ℕ, 2 ^ j * D ^ j ≤ (m + j) ! := by
    intro j
    induction j with
    | zero => exact Nat.factorial_pos m
    | succ j ih =>
      have hm_ge : 2 * D ≤ m + j + 1 := by omega
      calc 2 ^ (j + 1) * D ^ (j + 1)
          = (2 * D) * (2 ^ j * D ^ j) := by ring
        _ ≤ (m + j + 1) * (m + j) ! := Nat.mul_le_mul hm_ge ih
        _ = (m + (j + 1)) ! := by
          have : m + (j + 1) = (m + j) + 1 := by omega
          rw [this, Nat.factorial_succ]
  have h2k : A * D ^ m < 2 ^ k := by
    have hlt := Nat.lt_two_pow_self (n := k)
    omega
  calc A * D ^ (m + k)
      = (A * D ^ m) * D ^ k := by ring
    _ < 2 ^ k * D ^ k := Nat.mul_lt_mul_of_pos_right h2k (Nat.pow_pos hD)
    _ ≤ (m + k) ! := hstep k

/-- `AbcInequalityRationals.Statement` implies `2^n + 1` is powerful for only finitely many `n`
(`FC.Erdos936.erdos_936_two_pow_add_one_statement`). -/
theorem fc_erdos_936_two_pow_add_one_of_alpoge (hAbc : AbcInequalityRationals.Statement) :
    FC.Erdos936.erdos_936_two_pow_add_one_statement := by
  rw [FC.Erdos936.erdos_936_two_pow_add_one_statement, FC.Erdos936.EventuallyNotPowerful,
    Filter.eventually_atTop]
  let B : ℕ := tower 3 (12 * 1 + 90) ^ 4 * 2 ^ 6
  refine ⟨B + 1, ?_⟩
  intro n hn hpow
  have hle := le_of_add_one_powerful hAbc (Nat.pow_pos (by decide : 0 < 2)) hpow
  have hrad6 : naturalRadical (2 ^ n) ^ 6 ≤ 2 ^ 6 :=
    Nat.pow_le_pow_left (naturalRadical_two_pow_le n) 6
  have h2n_le : 2 ^ n ≤ B := hle.trans (Nat.mul_le_mul_left _ hrad6)
  have hlt := Nat.lt_two_pow_self (n := n)
  omega

/-- `AbcInequalityRationals.Statement` implies `2^n - 1` is powerful for only finitely many `n`
(`FC.Erdos936.erdos_936_two_pow_sub_one_statement`). -/
theorem fc_erdos_936_two_pow_sub_one_of_alpoge (hAbc : AbcInequalityRationals.Statement) :
    FC.Erdos936.erdos_936_two_pow_sub_one_statement := by
  rw [FC.Erdos936.erdos_936_two_pow_sub_one_statement, FC.Erdos936.EventuallyNotPowerful,
    Filter.eventually_atTop]
  let B : ℕ := tower 3 (12 * 1 + 90) ^ 4 * 2 ^ 6
  refine ⟨B + 2, ?_⟩
  intro n hn hpow
  have h2n_ge : 2 ≤ 2 ^ n := by
    have hn1 : 1 ≤ n := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
  have hle := le_of_sub_one_powerful hAbc h2n_ge hpow
  have hrad6 : naturalRadical (2 ^ n) ^ 6 ≤ 2 ^ 6 :=
    Nat.pow_le_pow_left (naturalRadical_two_pow_le n) 6
  have h2n_le : 2 ^ n ≤ B := hle.trans (Nat.mul_le_mul_left _ hrad6)
  have hlt := Nat.lt_two_pow_self (n := n)
  omega

/-- `AbcInequalityRationals.Statement` implies `n! + 1` is powerful for only finitely many `n`
(`FC.Erdos936.erdos_936_factorial_add_one_statement`). -/
theorem fc_erdos_936_factorial_add_one_of_alpoge (hAbc : AbcInequalityRationals.Statement) :
    FC.Erdos936.erdos_936_factorial_add_one_statement := by
  rw [FC.Erdos936.erdos_936_factorial_add_one_statement, FC.Erdos936.EventuallyNotPowerful,
    Filter.eventually_atTop]
  let K4 : ℕ := tower 3 (12 * 1 + 90) ^ 4
  obtain ⟨N, hN⟩ := factorial_beats_geometric K4 4096 (by decide)
  refine ⟨N, ?_⟩
  intro n hn hpow
  have hle := le_of_add_one_powerful hAbc (Nat.factorial_pos n) hpow
  have hrad6 : naturalRadical (n !) ^ 6 ≤ 4096 ^ n := by
    have h46 : (4 ^ n) ^ 6 = 4096 ^ n := by
      rw [← pow_mul, mul_comm n 6, pow_mul]
      norm_num
    rw [← h46]
    exact Nat.pow_le_pow_left (naturalRadical_factorial_le n) 6
  have hfact_le : n ! ≤ K4 * 4096 ^ n := hle.trans (Nat.mul_le_mul_left _ hrad6)
  have hfact_gt : K4 * 4096 ^ n < n ! := hN n hn
  omega

/-- `AbcInequalityRationals.Statement` implies `n! - 1` is powerful for only finitely many `n`
(`FC.Erdos936.erdos_936_factorial_sub_one_statement`). -/
theorem fc_erdos_936_factorial_sub_one_of_alpoge (hAbc : AbcInequalityRationals.Statement) :
    FC.Erdos936.erdos_936_factorial_sub_one_statement := by
  rw [FC.Erdos936.erdos_936_factorial_sub_one_statement, FC.Erdos936.EventuallyNotPowerful,
    Filter.eventually_atTop]
  let K4 : ℕ := tower 3 (12 * 1 + 90) ^ 4
  obtain ⟨N, hN⟩ := factorial_beats_geometric K4 4096 (by decide)
  refine ⟨max N 2, ?_⟩
  intro n hn hpow
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  have hfact_ge : 2 ≤ n ! := by
    calc 2 = 2 ! := by decide
      _ ≤ n ! := Nat.factorial_le hn2
  have hle := le_of_sub_one_powerful hAbc hfact_ge hpow
  have hrad6 : naturalRadical (n !) ^ 6 ≤ 4096 ^ n := by
    have h46 : (4 ^ n) ^ 6 = 4096 ^ n := by
      rw [← pow_mul, mul_comm n 6, pow_mul]
      norm_num
    rw [← h46]
    exact Nat.pow_le_pow_left (naturalRadical_factorial_le n) 6
  have hfact_le : n ! ≤ K4 * 4096 ^ n := hle.trans (Nat.mul_le_mul_left _ hrad6)
  have hfact_gt : K4 * 4096 ^ n < n ! := hN n hnN
  omega

end Erdos936Bridge

#print axioms Erdos936Bridge.fc_erdos_936_two_pow_add_one_of_alpoge
#print axioms Erdos936Bridge.fc_erdos_936_two_pow_sub_one_of_alpoge
#print axioms Erdos936Bridge.fc_erdos_936_factorial_add_one_of_alpoge
#print axioms Erdos936Bridge.fc_erdos_936_factorial_sub_one_of_alpoge
