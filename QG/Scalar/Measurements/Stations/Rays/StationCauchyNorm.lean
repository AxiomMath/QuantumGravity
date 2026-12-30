import QG.Scalar.Measurements.Stations.Rays.StationCauchySubmodule
import QG.Scalar.Measurements.Stations.Rays.StationCauchyTotal
import QG.Scalar.Measurements.Stations.Rays.StationCauchy
import QG.Scalar.Measurements.Stations.Rays.StationJoinedWeak
import QG.Scalar.Measurements.Stations.Rays.StationJoinedForm

/-! Compact Cauchy test functionals determine the norm of a regular cut. -/

noncomputable section

open QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private compactRadial_zero from QG.Scalar.Measurements.Stations.Rays.StationCauchySubmodule
open private stationInsideWeak from QG.Scalar.Measurements.Stations.Rays.StationJoinedWeak
open private stationCutListLinear from QG.Scalar.Measurements.Stations.Rays.StationJoinedForm

theorem stationCauchyNorm {t : ℝ} (ht : 0 < t) (a : Bool)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (x : StationCutInside ht a S P) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ z : StationCutList t S P, StationCauchyTest a z →
      ∀ L ≥ (0:ℝ), (∀ y : StationCutInside ht a S P, |y.val.form z| ≤ L * ‖y‖) →
        |x.val.form z| ≤ A * L) :
    ‖x‖ ≤ A := by
  let complete : CompleteSpace (StationCutInside ht a S P) :=
    (stationCutProduct_closed ht a S P).completeSpace_coe
  obtain ⟨Z, hZ⟩ := stationCauchySubmodule ht a S P
  let B : StationCutInside ht a S P →ₗ[ℝ] StationCutList t S P →ₗ[ℝ] ℝ :=
    stationCutListLinear.comp (stationCutProduct ht a S P).subtype
  refine stationCauchyTotal B Z ?_ ?_ x hA ?_
  · intro z
    exact (StationCutList.continuous_form t S P).comp (continuous_subtype_val.prodMk continuous_const)
  · intro v hv
    apply stationInsideWeak v
    intro w hw _
    have hwTest : StationCauchyTest a w.val := by
      obtain ⟨i, hi, hOff⟩ := hw
      intro j
      by_cases hj : j = i
      · subst j
        exact hi
      · rw [hOff j hj]
        exact compactRadial_zero ht _
    exact hv w.val ((hZ w.val).2 hwTest)
  · intro z hz L hL hBound
    exact h z ((hZ z).1 hz) L hL hBound

end QG.Scalar.Measurements.Stations
