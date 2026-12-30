import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceStrict

/-! The vacuum and positive faces on one signed family. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {b τ : ℝ} {center : Param} {hχ : Completion χ}

/-- The vacuum control is the value at the reference point of the
selected chart. Keep the raw realization to use its exact affine clock. -/
theorem SeedBox.vacuum (B : SeedBox e hχ b τ center) :
    ∃ (R : SeedDiamondRawInputs e 0 τ b) (hs : Seed c χ (0,center.2) 0),
      let D := R.realize hχ hs
      HEq D (B.D (0,center.2)) ∧ SeedVacuumFaceGeometry D τ ∧
      ∀ C ≥ B.C, Strict D C false := by
  have hz := (B.label _ B.reference).trans (seedLabel_zero_strength χ center.2)
  obtain ⟨R,hs,hD⟩ := B.raw _ B.reference
  rw [← hD]
  clear hD
  generalize B.z (0,center.2) = z at hz R hs ⊢
  subst z
  exact ⟨R,hs,HEq.rfl,R.vacuum_face hχ hs,fun C hC =>
    R.vacuum_strict hχ hs ((show (1 : ℝ) ≤ 4 by norm_num).trans (B.strict.1.trans hC))⟩

/-- Allow the common constant to cover both incoming norm comparisons. -/
theorem SeedBox.strict_at (B : SeedBox e hχ b τ center) {C : ℝ} (hC : B.C ≤ C)
    {θ : Param} (hθ : θ ∈ closedBall center B.r) : Strict (B.D θ) C true := by
  obtain ⟨h₁,h⟩ := B.strict.2 θ hθ
  have hpos : 0 < B.C := zero_lt_one.trans_le h₁
  refine ⟨h₁.trans hC,fun r hr => ?_⟩
  obtain ⟨hLow,hHigh⟩ := h r hr
  constructor
  · intro ht
    have hi := one_div_le_one_div_of_le hpos hC
    simp only [one_div] at hi
    obtain ⟨hu,hR,hW⟩ := hLow ht
    exact ⟨hi.trans hu,hi.trans hR,hi.trans hW⟩
  · intro j hj A d
    obtain ⟨hl,hu⟩ := hHigh j hj
    exact ⟨(div_le_div_of_nonneg_left (by positivity) hpos hC).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) (sq_nonneg _))⟩

end QG.Scalar.Measurements.Stations
