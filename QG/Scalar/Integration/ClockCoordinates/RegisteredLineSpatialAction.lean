import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialRead
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Spatial actions on the common fine-label product measure. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false

variable (μ : Measure Front.Fine) [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)

theorem lineSpatialAction_preserving (T : Front.Fine → Front.Fine)
    (hT : MeasurePreserving T μ μ) (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) :
    MeasurePreserving (fun q : Front.Fine × Space3 => (T q.1, B q.2 - Y)) ν ν := by
  have hSpace : MeasurePreserving (fun k : Space3 => B k - Y) volume volume := by
    have hB : MeasurePreserving B (volume : Measure Space3) volume := B.measurePreserving
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right (volume : Measure Space3) (-Y)).comp hB
  exact hT.prod hSpace

omit [IsFiniteMeasure μ] in
private def lineSpatialUnitary (U : Unitary completedHilbert completedHilbert) :
    Lp completedHilbert.E 2 ν →ₗᵢ[ℂ] Lp completedHilbert.E 2 ν where
  toLinearMap := ((unitaryOp U).compLpL 2 ν).toLinearMap
  norm_map' v := by
    have h : ∀ᵐ q ∂ν, ‖((unitaryOp U).compLpL 2 ν v) q‖ = ‖v q‖ := by
      filter_upwards [(unitaryOp U).coeFn_compLpL v] with q hq
      exact (congrArg norm hq).trans (U.norm_map (v q))
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hq => hq.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ hq => hq.ge))

/-- Pull back the label and spatial coordinate and apply the physical
unitary to each value. -/
def lineSpatialAction (U : Unitary completedHilbert completedHilbert)
    (T : Front.Fine → Front.Fine) (hT : MeasurePreserving T μ μ)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) :
    Lp completedHilbert.E 2 ν →ₗᵢ[ℂ] Lp completedHilbert.E 2 ν :=
  (lineSpatialUnitary μ U).comp
    (Lp.compMeasurePreservingₗᵢ ℂ _ (lineSpatialAction_preserving μ T hT B Y))

theorem lineSpatialAction_ae (U : Unitary completedHilbert completedHilbert)
    (T : Front.Fine → Front.Fine) (hT : MeasurePreserving T μ μ)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3) (v : Lp completedHilbert.E 2 ν) :
    ∀ᵐ q ∂ν, lineSpatialAction μ U T hT B Y v q = U (v (T q.1, B q.2 - Y)) := by
  let h := lineSpatialAction_preserving μ T hT B Y
  let w := Lp.compMeasurePreserving _ h v
  change ∀ᵐ q ∂ν, ((unitaryOp U).compLpL 2 ν w) q = U (v (T q.1, B q.2 - Y))
  filter_upwards [(unitaryOp U).coeFn_compLpL w, Lp.coeFn_compMeasurePreserving v h] with q hu hq
  exact hu.trans (congrArg (unitaryOp U) hq)

end QG.Scalar.Integration.RegisteredClockBlocks
