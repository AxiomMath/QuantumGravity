import QG.Scalar.Scattering.AnnularFrames.CellAnnularCommonSections
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestVelocityProduct

/-! The coefficientwise fit of a velocity chart on the same velocity measure. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame

open private velocityMeasure_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry

variable {c : Constants} {x : Realized c} {massFloor : ℝ}
  (K : VelocityChart x massFloor) (Y : Unitary x.H x.H)

/-- The coefficientwise change by the inverse of the supplied reference fit. -/
def fittedVelocityChart : x.H.E →L[ℂ] Lp x.H.E 2 velocityMeasure :=
  (annularMapLp velocityMeasure Y.symm.toLinearIsometry).toContinuousLinearMap.comp K.chart

theorem ae_fittedVelocityChart (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, fittedVelocityChart K Y v u = Y.symm (K.chart v u) :=
  ae_annularMapLp velocityMeasure Y.symm.toLinearIsometry (K.chart v)

theorem fittedVelocityChart_recover (v : x.H.E) :
    annularMapLp velocityMeasure Y.toLinearIsometry (fittedVelocityChart K Y v) = K.chart v := by
  apply Lp.ext
  filter_upwards [ae_annularMapLp velocityMeasure Y.toLinearIsometry (fittedVelocityChart K Y v),
    ae_fittedVelocityChart K Y v] with u hu hf
  rw [hu, hf]
  exact Y.apply_symm_apply _

theorem fittedVelocityChart_norm (v : x.H.E) :
    ‖fittedVelocityChart K Y v‖ = ‖numberAt x 3 (massCut x massFloor v)‖ :=
  ((annularMapLp velocityMeasure Y.symm.toLinearIsometry).norm_map (K.chart v)).trans (K.chartNorm v)

theorem fittedVelocityChart_range (f : Lp x.H.E 2 velocityMeasure) :
    (∀ᵐ u ∂velocityMeasure, massCut x massFloor (Y (f u)) = Y (f u)) ↔
      ∃ v, fittedVelocityChart K Y v = f := by
  let g := annularMapLp velocityMeasure Y.toLinearIsometry f
  have hg := ae_annularMapLp velocityMeasure Y.toLinearIsometry f
  constructor
  · intro hf
    have hmass : ∀ᵐ u ∂velocityMeasure, massCut x massFloor (g u) = g u := by
      filter_upwards [hg, hf] with u hu hfu
      rw [hu]
      exact hfu
    obtain ⟨v, hv⟩ := (K.chartRange g).mp hmass
    refine ⟨v, Lp.ext ?_⟩
    filter_upwards [ae_fittedVelocityChart K Y v, hg] with u hu hgu
    rw [hu, hv, hgu]
    exact Y.symm_apply_apply _
  · rintro ⟨v, rfl⟩
    filter_upwards [ae_fittedVelocityChart K Y v, (K.chartRange _).mpr ⟨v, rfl⟩] with u hu hv
    rw [hu, Y.apply_symm_apply]
    exact hv

theorem ae_fittedVelocityChart_charge (B : Set Four) (hB : MeasurableSet B) (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, fittedVelocityChart K Y (x.F.charge.P B v) u =
      Y.symm (x.F.charge.P B (Y (fittedVelocityChart K Y v u))) := by
  filter_upwards [ae_fittedVelocityChart K Y (x.F.charge.P B v),
    ae_fittedVelocityChart K Y v, K.chartCharge B hB v] with u hu hw hc
  rw [hu, hw, Y.apply_symm_apply, hc]

theorem ae_fittedVelocityChart_boost (A : Lorentz) (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, fittedVelocityChart K Y (x.F.boost A v) u =
      Y.symm (x.F.boost A (Y (fittedVelocityChart K Y v (velocityAction (inverseBoost A) u)))) := by
  have h := (velocityAction_measurePreserving (inverseBoost A)).quasiMeasurePreserving.ae
    (ae_fittedVelocityChart K Y v)
  filter_upwards [ae_fittedVelocityChart K Y (x.F.boost A v), h, K.chartBoost A v] with u hu hw hc
  change fittedVelocityChart K Y v (velocityAction (inverseBoost A) u) = _ at hw
  rw [hu, hw, Y.apply_symm_apply, hc]
  rfl

theorem ae_fittedVelocityChart_sign (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, fittedVelocityChart K Y (x.θ.boundary.symmetry.sign v) u =
      Y.symm (x.θ.boundary.symmetry.sign (Y (fittedVelocityChart K Y v u))) := by
  filter_upwards [ae_fittedVelocityChart K Y (x.θ.boundary.symmetry.sign v),
    ae_fittedVelocityChart K Y v, K.chartParity v] with u hu hw hs
  rw [hu, hw, Y.apply_symm_apply, hs]

theorem ae_fittedVelocityChart_mate (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, fittedVelocityChart K Y (x.θ.boundary.symmetry.mate v) u =
      Y.symm (x.θ.boundary.symmetry.mate (Y (fittedVelocityChart K Y v (-u)))) := by
  have h := velocityMeasure_neg.quasiMeasurePreserving.ae (ae_fittedVelocityChart K Y v)
  filter_upwards [ae_fittedVelocityChart K Y (x.θ.boundary.symmetry.mate v), h, K.chartReversal v] with u hu hw hm
  change fittedVelocityChart K Y v (-u) = _ at hw
  rw [hu, hw, Y.apply_symm_apply, hm]

end QG.Scalar.Scattering.AnnularFrame
