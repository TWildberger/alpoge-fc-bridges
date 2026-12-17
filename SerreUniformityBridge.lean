import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Bridge & Specification-Gap Audit: `SerreUniformityQuestion.Statement` and `SerreUniformity.serre_uniformity`

Author: Tyler Wildberger

Connects the published headline theorem `SerreUniformityQuestion.Statement`
(`statements/SerreUniformityQuestion.lean`, proved across projects 04, 06, 07, 08 of
`AndrewVSutherland/alpoge-anon-claude`) to `FormalConjectures/Paper/SerreUniformity.lean`
(`SerreUniformity.serre_uniformity`, commit `dafc97c4` of `google-deepmind/formal-conjectures`).

## Verified Unconditional Galois-Action Equivalence (`Full → HasFullTorsionAction`)

In `SerreUniformityQuestion`, surjectivity of the mod-`p` Galois representation is stated via
an explicit `ZMod p`-basis embedding `e : (Fin 2 → ZMod p) →+ Points W` exhausting the `p`-torsion
and realizing every `g : GL (Fin 2) (ZMod p)` by `σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ`.
In `FormalConjectures/Paper/SerreUniformity.lean`, surjectivity is stated basis-freely via
`HasFullTorsionAction E p`: every additive automorphism `f : T ≃+ T` of
`T = AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)` is induced
by some Galois automorphism `σ`.

We prove unconditionally (`full_imp_hasFullTorsionAction`, without needing the rank-2 elliptic
torsion structure theorem) that for every `NeZero p`, `GaloisImages.Full E p` implies
`FC.SerreUniformity.HasFullTorsionAction E p` by constructing the induced additive equivalence
`(Fin 2 → ZMod p) ≃+ T`, upgrading any `f : T ≃+ T` to a `ZMod p`-linear equivalence on
`Fin 2 → ZMod p`, and converting it into `g : GL (Fin 2) (ZMod p)` via `LinearEquiv.toMatrix'`.

## Isolated Non-CM Specification Gap (`RationalCMJInvariantClassification`)

* `SerreUniformityQuestion` assumes analytic non-CM on complex `PeriodPair` lattices:
  `WithoutComplexMultiplication E` (`∀ σ L, ... → ∀ α : ℂ, α · Λ ⊆ Λ → ∃ n : ℤ, α = n`).
* `FormalConjectures` assumes algebraic exclusion of the 13 rational CM `j`-invariants:
  `E.j ∉ cmJInvariants` (`{0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000,
  16581375, -884736000, -147197952000, -262537412640768000}`).

Bridging `E.j ∉ cmJInvariants → WithoutComplexMultiplication E` requires the complete
classification of rational CM `j`-invariants across **all** imaginary quadratic orders of class
number one (the 9 fundamental discriminants of Baker–Heegner–Stark plus the 4 non-maximal
conductors, totaling 13 singular moduli) together with the complex uniformization comparison
between `WeierstrassCurve ℚ` invariants and `PeriodPair` endomorphisms, which is not yet in
Mathlib `v4.34.1`. We isolate that exact specification bridge as
`RationalCMJInvariantClassification` and prove:
* `fc_serre_uniformity_above_of_withoutCM`: unconditional on CM classification, every
  `E : WeierstrassCurve ℚ` with `[E.IsElliptic]` and `WithoutComplexMultiplication E` satisfies
  `FC.SerreUniformity.HasFullTorsionAction E p` for every prime `p > 2 ^ 2 ^ 161`.
* `fc_serre_uniformity_of_alpoge`: `SerreUniformityQuestion.Statement →
  RationalCMJInvariantClassification → FC.SerreUniformity.serre_uniformity_statement`
  (with explicit witness `C = 2 ^ 2 ^ 161`).
-/

namespace FC.SerreUniformity

/-- The thirteen rational CM `j`-invariants (`FormalConjectures/Paper/SerreUniformity.lean`,
commit `dafc97c4`). -/
def cmJInvariants : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
    -12288000, 16581375, -884736000, -147197952000, -262537412640768000}

open scoped Classical in
/-- Every additive automorphism of `E[p]` is induced by a Galois automorphism
(`FormalConjectures/Paper/SerreUniformity.lean`). -/
def HasFullTorsionAction (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
  ∀ f : T ≃+ T, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
    ∀ P : T, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P.val = (f P).val

/-- Serre's uniformity question over `ℚ` (`FormalConjectures/Paper/SerreUniformity.lean`). -/
def serre_uniformity_statement : Prop :=
  ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p

end FC.SerreUniformity

section StatementCopy

-- Copy of statements/SerreUniformityQuestion.lean (sha256 3b3654d52d7d8096451c355c56aec2aa982cf050ce5f8dd8384aad0d6473f8cc),
-- without its import line and without its `theorem statement : Statement := sorry` placeholder.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SerreUniformityQuestion

section

open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real

open scoped Classical MatrixGroups

namespace GaloisImages

variable {F : Type} [Field F]

abbrev Points (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def arithmeticAction (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Points W →+ Points W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def WithoutComplexMultiplication (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def ContainsSpecialLinear (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

def Full (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

end GaloisImages

end

section

open NumberField Module WeierstrassCurve

open scoped Classical

def StrongUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨ ¬ (p : ℤ) ∣ discr F →
          ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
            Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

section

open NumberField Module WeierstrassCurve

open scoped Classical

def SerreUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p →
    ¬ (p : ℤ) ∣ discr F →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

section

open WeierstrassCurve Polynomial

open scoped Classical

def SerreUniformityRatAbove (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → B < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

open NumberField Module GaloisImages in
def LargeImageAbove (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic], WithoutComplexMultiplication W → ∀ p : ℕ, p.Prime →
    c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)

def Statement : Prop :=
  LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
  StrongUniformity ∧
  SerreUniformity ∧
  SerreUniformityRatAbove (2 ^ 2 ^ 161)

end SerreUniformityQuestion

end StatementCopy

namespace SerreUniformityBridge

open SerreUniformityQuestion SerreUniformityQuestion.GaloisImages
open WeierstrassCurve Matrix
open scoped Classical MatrixGroups

/-- The non-CM specification gap separating `FormalConjectures` (exclusion of the 13 rational
CM `j`-invariants across all 9 fundamental and 4 non-maximal imaginary-quadratic orders of class
number one) from `SerreUniformityQuestion` (triviality of complex `PeriodPair` lattice multipliers). -/
def RationalCMJInvariantClassification : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    E.j ∉ FC.SerreUniformity.cmJInvariants → WithoutComplexMultiplication E

private lemma zmod_vec_nsmul_p (p : ℕ) (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [CharP.cast_eq_zero]

private noncomputable def addEquivToLinearEquivZMod {p : ℕ} [NeZero p]
    (φ : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p)) :
    (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
  { φ with
    map_smul' := fun c v => by
      have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
      have hsmul : ∀ w : Fin 2 → ZMod p, c • w = c.val • w := by
        intro w
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, hc]
      simp only [RingHom.id_apply]
      change φ (c • v) = c • φ v
      rw [hsmul v, hsmul (φ v)]
      exact map_nsmul φ c.val v }

/-- **Unconditional Torsion-Action Bridge**: `GaloisImages.Full E p` implies Formal Conjectures'
basis-free `FC.SerreUniformity.HasFullTorsionAction E p` for every `NeZero p` (without requiring
any rank-2 elliptic torsion structure theorem). -/
theorem full_imp_hasFullTorsionAction (E : WeierstrassCurve ℚ) (p : ℕ) [NeZero p]
    (hFull : Full E p) : FC.SerreUniformity.HasFullTorsionAction E p := by
  rcases hFull with ⟨e, he_inj, he_surj, hGal⟩
  let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
  have he_mem : ∀ v : Fin 2 → ZMod p, e v ∈ T := by
    intro v
    change (p : ℤ) • e v = 0
    rw [natCast_zsmul, ← map_nsmul, zmod_vec_nsmul_p, map_zero]
  let eHom : (Fin 2 → ZMod p) →+ T :=
    { toFun := fun v => ⟨e v, he_mem v⟩
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun u v => Subtype.ext (map_add e u v) }
  have heHom_bij : Function.Bijective eHom := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      exact he_inj (congrArg Subtype.val huv)
    · intro P
      have hP : p • P.val = 0 := by
        have hz : (p : ℤ) • P.val = 0 := P.property
        rwa [natCast_zsmul] at hz
      rcases he_surj P.val hP with ⟨v, hv⟩
      exact ⟨v, Subtype.ext hv⟩
  let eEquiv : (Fin 2 → ZMod p) ≃+ T := AddEquiv.ofBijective eHom heHom_bij
  intro f
  let φ : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p) :=
    eEquiv.trans (f.trans eEquiv.symm)
  let φLin : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p) :=
    addEquivToLinearEquivZMod φ
  let φGL : LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv φLin
  let g : GL (Fin 2) (ZMod p) := Matrix.GeneralLinearGroup.toLin.symm φGL
  have hg_apply : ∀ v : Fin 2 → ZMod p, (g.1 *ᵥ v) = φ v := by
    intro v
    have hlin := Matrix.GeneralLinearGroup.toLin_apply g v
    rw [MulEquiv.apply_symm_apply] at hlin
    exact hlin.symm
  rcases hGal g with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  intro P
  obtain ⟨v, rfl⟩ := heHom_bij.2 P
  have h1 : Affine.Point.map (W' := E) σ.toAlgHom (eHom v).val = e (g.1 *ᵥ v) := hσ v
  rw [h1, hg_apply v]
  have h2 : e (φ v) = (eEquiv (eEquiv.symm (f (eEquiv v)))).val := rfl
  rw [h2, AddEquiv.apply_symm_apply]
  rfl

/-- Unconditional on CM classification: `SerreUniformityQuestion.Statement` gives
`FC.SerreUniformity.HasFullTorsionAction E p` for every elliptic curve `E / ℚ` satisfying
`WithoutComplexMultiplication E` and every prime `p > 2 ^ 2 ^ 161`. -/
theorem fc_serre_uniformity_above_of_withoutCM
    (hStmt : SerreUniformityQuestion.Statement)
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hNoCM : WithoutComplexMultiplication E)
    (p : ℕ) (hp : p.Prime) (hp_gt : 2 ^ 2 ^ 161 < p) :
    FC.SerreUniformity.HasFullTorsionAction E p := by
  have hΔ : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  rcases hStmt.2.2.2 E p hΔ hNoCM hp hp_gt with ⟨e, ⟨he_inj, he_surj⟩, hGal⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  exact full_imp_hasFullTorsionAction E p ⟨e, he_inj, he_surj, hGal⟩

/-- Full bridge from `SerreUniformityQuestion.Statement` and
`RationalCMJInvariantClassification` to `FC.SerreUniformity.serre_uniformity_statement`
(witnessed at `C = 2 ^ 2 ^ 161`). -/
theorem fc_serre_uniformity_of_alpoge
    (hStmt : SerreUniformityQuestion.Statement)
    (hCM : RationalCMJInvariantClassification) :
    FC.SerreUniformity.serre_uniformity_statement := by
  refine ⟨2 ^ 2 ^ 161, ?_⟩
  intro E hEll hj p hp hp_gt
  exact fc_serre_uniformity_above_of_withoutCM hStmt E (hCM E hj) p hp hp_gt

end SerreUniformityBridge

#print axioms SerreUniformityBridge.full_imp_hasFullTorsionAction
#print axioms SerreUniformityBridge.fc_serre_uniformity_above_of_withoutCM
#print axioms SerreUniformityBridge.fc_serre_uniformity_of_alpoge
