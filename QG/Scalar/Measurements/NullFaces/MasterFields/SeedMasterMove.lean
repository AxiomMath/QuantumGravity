import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiCommonMove

/-! Retain the signed vertex witnesses through the affine read and energy estimates. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (polarGauge Bondi)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- A fixed Bondi displacement together with its signed metric and scalar
extensions. All harmonics will use these same three functions. -/
structure SeedMasterMove (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (h : Source) where
  ξ : Four → Four
  K : FlatFaceRayPoint → Tensor
  E : FlatFaceRayPoint → ℝ
  gauge : let D := P.realize hχ hz
          polarGauge D.q D.patch ξ (movePoints D.g D.field h ξ)
  bondi : let D := P.realize hχ hz
          Bondi D (movePoints D.g D.field h ξ).1
  metricSmooth : ∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n)
  metric : let D := P.realize hχ hz
           ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
             (movePoints D.g D.field h ξ).1 (radialMap D.q a n) = a.2^2 • K (a,n)
  scalarSmooth : ∀ a ∈ P.U ×ˢ P.S, ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m E (a,n)
  axis : ∀ u ∈ P.U, ∀ n : Space3, E ((u,0),n) = E ((u,0),0)
  scalar : let D := P.realize hχ hz
           ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
             E (a,n) = (movePoints D.g D.field h ξ).2 (radialMap D.q a n)

theorem SeedMasterMove.onCut {P : SeedDiamondRawInputs e z τ b}
    {hχ : Completion χ} {hz : Seed c χ θ z} {h : Source} (V : SeedMasterMove P hχ hz h) :
    ∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m V.E ((0,r),n.val) :=
  fun r hr n => V.scalarSmooth (0,r) ⟨P.zero_u,P.arc hr⟩ n.val

theorem SeedDiamondRawInputs.signedGreen_masterMove
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → Nonempty (SeedMasterMove P hχ hz (A-R)) := by
  intro D J R A hR hA
  obtain ⟨ξ,K,E,hg,hb,hK,hm,hE,h₀,hs⟩ := P.signedGreen_bondiMove_axis hχ hz hR hA
  exact ⟨⟨ξ,K,E,hg,hb,hK,hm,hE,h₀,hs⟩⟩

end QG.Scalar.Laboratory
