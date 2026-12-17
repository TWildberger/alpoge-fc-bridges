import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Bridge & Good-Reduction Audit: `EllipticPrimitiveDivisors.Statement` and Silverman's Primitive Divisor Theorem (`EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors`)

Author: Tyler Wildberger

Connects the standalone further theorem `EllipticPrimitiveDivisors.Statement`
(`further/statements/EllipticPrimitiveDivisors.lean`, proved in project 05 as
`Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.exists_ellipticPrimitiveDivisor`
of `AndrewVSutherland/alpoge-anon-claude`) to
`FormalConjectures/Wikipedia/EllipticDivisibilitySequence.lean`
(`EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors`, commit `dafc97c4` of
`google-deepmind/formal-conjectures`).

## Verified Results & Specification-Gap Isolation

1. **Direct Short-Weierstrass Denominator Sequence Bridge (`xDen_hasPrimitivePrimeDivisor_atTop_of_alpoge`):**
   Unconditionally (with no auxiliary hypotheses), `EllipticPrimitiveDivisors.Statement` implies
   that for every scaling-minimal short Weierstrass curve `y² = x³ + Ax + B` (`4A³ + 27B² ≠ 0`)
   and non-torsion rational point `P`, the denominator sequence `n ↦ (xDen (n.natAbs • P) : ℤ)`
   satisfies `FC.HasPrimitivePrimeDivisor` for every `n ≥ N` (for one uniform explicit threshold `N`).
2. **Rank-of-Apparition Finite-Bad-Prime Elimination (`eventually_hasPrimitivePrimeDivisor_of_goodPrimeSupport`):**
   When transferring primitive divisors from `xDen (m • P)` on a scaling-minimal integral short
   Weierstrass model to a general rational division-polynomial sequence `(W n : ℚ) = (E.ψ n).evalEval x y`
   (`IsNonsingularEDS W`), finitely many bad primes `S` (primes dividing `6 Δ_E`, rational model
   denominators, coordinate-scaling factors `u`, and initial denominators of `P`) break termwise
   divisibility comparison. We prove unconditionally that **finitely many excluded primes never
   obstruct eventual primitive divisors**: each `p ∈ S` can appear as a primitive divisor of
   `xDen (m • P)` at *at most one* positive index `m` (its rank of apparition `firstIdx p`), so for
   all `n > max N (S.sup firstIdx)` the primitive prime divisor supplied by
   `EllipticPrimitiveDivisors.Statement` necessarily lies outside `S` and transfers to `W n`.
3. **Isolated Mathlib `v4.34.1` Division-Polynomial Valuation Gap (`DivisionPolynomialGoodReductionSupport`):**
   Mathlib `v4.34.1` defines `WeierstrassCurve.ψ` algebraically without the multiplication-by-`m`
   rational-function identity `x(mP) = φ_m(P) / ψ_m(P)²` and its good-reduction `p`-adic valuation
   comparison across general rational Weierstrass isomorphisms. Isolating that local support lemma
   as `DivisionPolynomialGoodReductionSupport` yields
   `fc_silverman_eds_primitive_prime_divisors_of_alpoge`.
-/

namespace FC

/-- A prime `p : ℕ` is a primitive prime divisor of `W n` if `p` divides `W n` and does not
divide `W k` for any `1 ≤ k < n`
(`FormalConjecturesForMathlib/NumberTheory/PrimitivePrimeDivisor.lean`, commit `dafc97c4`). -/
def IsPrimitivePrimeDivisor {α β : Type*} [NatCast α] [NatCast β] [Dvd β]
    (W : α → β) (n : ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ (p : β) ∣ W n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ ((p : β) ∣ W k)

/-- `W n` has a primitive prime divisor if some prime `p` divides `W n` without dividing `W k`
for any `1 ≤ k < n` (`FormalConjecturesForMathlib/NumberTheory/PrimitivePrimeDivisor.lean`). -/
def HasPrimitivePrimeDivisor {α β : Type*} [NatCast α] [NatCast β] [Dvd β]
    (W : α → β) (n : ℕ) : Prop :=
  ∃ p : ℕ, IsPrimitivePrimeDivisor W n p

namespace EllipticDivisibilitySequence

/-- `W : ℤ → ℤ` is a normalized nonsingular elliptic divisibility sequence
(`FormalConjectures/Wikipedia/EllipticDivisibilitySequence.lean`, commit `dafc97c4`). -/
def IsNonsingularEDS (W : ℤ → ℤ) : Prop :=
  IsEllipticDvdSequence W ∧
  W 1 = 1 ∧
  ∃ (E : WeierstrassCurve ℚ) (x y : ℚ),
    E.Δ ≠ 0 ∧ E.toAffine.Equation x y ∧
    ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y

/-- Silverman's Primitive Divisor Theorem (1988) as stated in
`FormalConjectures/Wikipedia/EllipticDivisibilitySequence.lean` (commit `dafc97c4`). -/
def silverman_eds_primitive_prime_divisors_statement : Prop :=
  ∀ W : ℤ → ℤ,
    IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
    ∀ᶠ n in Filter.atTop, FC.HasPrimitivePrimeDivisor W n

end EllipticDivisibilitySequence

end FC

section StatementCopy

-- Copy of further/statements/EllipticPrimitiveDivisors.lean (sha256 586052a3c1f7ca89c294ca11732c51cc44e3882b998932cebbaf0a6f45905cae),
-- without its import line.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticPrimitiveDivisors

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def arithmeticExplicitInequalities_5 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

def explicitInequalities_11 : ℕ → ℕ → ℕ := arithmeticExplicitInequalities_5 abcStatementTower_4

section

open IsDedekindDomain NumberField Real Module

def IsScalingMinimal (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

end

section

open Real Filter Topology WeierstrassCurve

def shortWeierstrass (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def negCubicDiscr (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

abbrev ShortWeierstrassPoint (A B : ℤ) : Type := (shortWeierstrass A B).toAffine.Point

end

section

open Real Polynomial

def xDen {A B : ℤ} : ShortWeierstrassPoint A B → ℕ
  | .zero => 0
  | .some x _ _ => x.den

end

section

open Real

def corollariesInProof_51 : ℕ := 15

def corollariesInProof_13 : ℕ := 8

def corollariesInProof_57 : ℕ := 26 + 3 * corollariesInProof_51

def corollariesInProof_63 (K : ℕ) : ℕ := 7 * K + 160

def corollariesInProof_283 : ℕ := 41 + 160 * corollariesInProof_57

def corollariesInProof_122 : ℕ := 4 ^ corollariesInProof_283 * (4 ^ corollariesInProof_283 - 1) / 2

def rangeFactorial_15 : ℕ :=
  ∑ i ∈ Finset.range (4 ^ (corollariesInProof_283 + 1)), ((i + 1) * (58).factorial) ^ 2

def rangeFactorial_9 : ℕ := 2 * (4 ^ (corollariesInProof_283 + 1) - 1) * rangeFactorial_15

def corollariesInProof_61 (K : ℕ) : ℕ := 2 * corollariesInProof_122 * corollariesInProof_63 K

def corollariesInProof_49 (H : ℕ) : ℕ := 7 * 9 ^ H

def corollariesInProof_121 (K : ℕ) : ℕ :=
  (corollariesInProof_49 (1 + corollariesInProof_13 * corollariesInProof_61 K) + 1) ^ 2 * (corollariesInProof_61 K + 1)

def maxRangeFactorial (K : ℕ) : ℕ := max rangeFactorial_9 (corollariesInProof_121 K)

end

section

open Real Polynomial

def EllipticPrimitiveDivisorBound (N : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ xDen (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ xDen (m • P)

def primitiveDivisorThreshold (K E : ℕ) : ℕ := 2 * (8 * maxRangeFactorial K * (2 * E + 20) + 1) + 1

end

def Statement : Prop :=
  EllipticPrimitiveDivisorBound (primitiveDivisorThreshold (integerConstant 49) (explicitInequalities_11 3 15))

end EllipticPrimitiveDivisors

end StatementCopy

namespace EllipticDivisibilityBridge

open EllipticPrimitiveDivisors Filter
open scoped Classical

/-- The explicit uniform primitive-divisor threshold from `EllipticPrimitiveDivisors`. -/
abbrev uniformThreshold : ℕ :=
  primitiveDivisorThreshold (integerConstant 49) (explicitInequalities_11 3 15)

/-- Integer-indexed denominator sequence `n ↦ (xDen (n.natAbs • P) : ℤ)` attached to a point `P`
on a short Weierstrass curve `y² = x³ + Ax + B`. -/
def xDenSeq {A B : ℤ} (P : ShortWeierstrassPoint A B) (n : ℤ) : ℤ :=
  (xDen (n.natAbs • P) : ℤ)

/-- **Unconditional Short-Weierstrass Denominator Bridge**: `EllipticPrimitiveDivisors.Statement`
directly gives `FC.HasPrimitivePrimeDivisor (xDenSeq P) n` for every `n ≥ uniformThreshold`
(hence `∀ᶠ n in Filter.atTop`). -/
theorem xDen_hasPrimitivePrimeDivisor_atTop_of_alpoge
    (hStmt : EllipticPrimitiveDivisors.Statement)
    (A B : ℤ) (hΔ : negCubicDiscr A B ≠ 0) (hMin : IsScalingMinimal A B)
    (P : ShortWeierstrassPoint A B) (hInf : ¬ IsOfFinAddOrder P) :
    ∀ᶠ n in Filter.atTop, FC.HasPrimitivePrimeDivisor (xDenSeq P) n := by
  rw [Filter.eventually_atTop]
  refine ⟨uniformThreshold, ?_⟩
  intro n hn
  rcases hStmt A B hΔ hMin P hInf n hn with ⟨p, hp, hdvd, hmin⟩
  refine ⟨p, hp, ?_, ?_⟩
  · simpa [xDenSeq] using Int.natCast_dvd_natCast.mpr hdvd
  · intro k hk1 hkn
    have hnot := hmin k (by omega) hkn
    simpa [xDenSeq] using mt Int.natCast_dvd_natCast.mp hnot

/-- Rank-of-apparition helper: the least positive index `m` at which `p ∣ xDen (m • P)` (or `0`
if `p` never divides `xDen (m • P)`). -/
private noncomputable def firstApparition {A B : ℤ} (P : ShortWeierstrassPoint A B) (p : ℕ) : ℕ :=
  if h : ∃ m : ℕ, 0 < m ∧ p ∣ xDen (m • P) then Nat.find h else 0

private lemma eq_firstApparition_of_primitive {A B : ℤ} (P : ShortWeierstrassPoint A B)
    {n p : ℕ} (hn : 0 < n) (hdvd : p ∣ xDen (n • P))
    (hnot : ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ xDen (m • P)) :
    n = firstApparition P p := by
  have hex : ∃ m : ℕ, 0 < m ∧ p ∣ xDen (m • P) := ⟨n, hn, hdvd⟩
  have hfa : firstApparition P p = Nat.find hex := dite_eq_left_of_eq_true (eq_true hex)
  rw [hfa]
  have hle : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn, hdvd⟩
  have hge : n ≤ Nat.find hex :=
    Nat.le_of_not_lt fun hlt =>
      let hspec := Nat.find_spec hex
      hnot (Nat.find hex) hspec.1 hlt hspec.2
  omega

/-- **Unconditional Finite-Bad-Prime Elimination Theorem**: If `W : ℤ → ℤ` agrees in prime
divisibility with `xDen (m • P)` outside *any* finite bad-prime set `S : Finset ℕ` (covering bad
reduction, `2, 3`, rational model denominators, scaling factors, and initial denominators of `P`),
then `EllipticPrimitiveDivisors.Statement` implies `∀ᶠ n in atTop, FC.HasPrimitivePrimeDivisor W n`. -/
theorem eventually_hasPrimitivePrimeDivisor_of_goodPrimeSupport
    (hStmt : EllipticPrimitiveDivisors.Statement)
    (W : ℤ → ℤ)
    (A B : ℤ) (hΔ : negCubicDiscr A B ≠ 0) (hMin : IsScalingMinimal A B)
    (P : ShortWeierstrassPoint A B) (hInf : ¬ IsOfFinAddOrder P)
    (S : Finset ℕ)
    (hGood : ∀ p : ℕ, p.Prime → p ∉ S → ∀ m : ℕ, 0 < m →
      ((p : ℤ) ∣ W m ↔ p ∣ xDen (m • P))) :
    ∀ᶠ n in Filter.atTop, FC.HasPrimitivePrimeDivisor W n := by
  rw [Filter.eventually_atTop]
  let N₀ : ℕ := max uniformThreshold (S.sup (firstApparition P) + 1) + 1
  refine ⟨N₀, ?_⟩
  intro n hn
  have hn_pos : 0 < n := by omega
  have hn_unif : uniformThreshold ≤ n := by
    have : uniformThreshold ≤ max uniformThreshold (S.sup (firstApparition P) + 1) := le_max_left _ _
    omega
  rcases hStmt A B hΔ hMin P hInf n hn_unif with ⟨p, hp, hdvd, hnot⟩
  have hp_not_mem : p ∉ S := by
    intro hpS
    have heq := eq_firstApparition_of_primitive P hn_pos hdvd hnot
    have hsup : firstApparition P p ≤ S.sup (firstApparition P) :=
      Finset.le_sup (f := firstApparition P) hpS
    have hbound : S.sup (firstApparition P) + 1 ≤ max uniformThreshold (S.sup (firstApparition P) + 1) :=
      le_max_right _ _
    omega
  refine ⟨p, hp, ?_, ?_⟩
  · exact (hGood p hp hp_not_mem n hn_pos).mpr hdvd
  · intro k hk1 hkn
    have hnot_k := hnot k (by omega) hkn
    exact mt (hGood p hp hp_not_mem k (by omega)).mp hnot_k

/-- Local good-reduction division-polynomial valuation specification bridge: every non-periodic
`IsNonsingularEDS W` admits a scaling-minimal integral short Weierstrass model `(A, B)`, a
non-torsion rational point `P`, and a finite bad-prime set `S` outside which prime divisibility of
`W m` (`(E.ψ m).evalEval x y`) matches prime divisibility of `xDen (m • P)`. -/
def DivisionPolynomialGoodReductionSupport : Prop :=
  ∀ W : ℤ → ℤ,
    FC.EllipticDivisibilitySequence.IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
    ∃ (A B : ℤ) (P : ShortWeierstrassPoint A B) (S : Finset ℕ),
      negCubicDiscr A B ≠ 0 ∧
      IsScalingMinimal A B ∧
      ¬ IsOfFinAddOrder P ∧
      ∀ p : ℕ, p.Prime → p ∉ S → ∀ m : ℕ, 0 < m →
        ((p : ℤ) ∣ W m ↔ p ∣ xDen (m • P))

/-- Full bridge from `EllipticPrimitiveDivisors.Statement` and
`DivisionPolynomialGoodReductionSupport` to
`FC.EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors_statement`. -/
theorem fc_silverman_eds_primitive_prime_divisors_of_alpoge
    (hStmt : EllipticPrimitiveDivisors.Statement)
    (hGoodBridge : DivisionPolynomialGoodReductionSupport) :
    FC.EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors_statement := by
  intro W hEDS hNonzero
  rcases hGoodBridge W hEDS hNonzero with ⟨A, B, P, S, hΔ, hMin, hInf, hGood⟩
  exact eventually_hasPrimitivePrimeDivisor_of_goodPrimeSupport
    hStmt W A B hΔ hMin P hInf S hGood

end EllipticDivisibilityBridge

#print axioms EllipticDivisibilityBridge.xDen_hasPrimitivePrimeDivisor_atTop_of_alpoge
#print axioms EllipticDivisibilityBridge.eventually_hasPrimitivePrimeDivisor_of_goodPrimeSupport
#print axioms EllipticDivisibilityBridge.fc_silverman_eds_primitive_prime_divisors_of_alpoge
