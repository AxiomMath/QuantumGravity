import QG.Scalar.Integration.Splitting.RegisteredGroupChart
import QG.Scalar.Integration.Splitting.RegisteredGroupLocal
import QG.Scalar.Integration.Splitting.RegisteredGroupSpectators

/-! Measurement and phase reads in the physical total-momentum sections. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields Scattering
open Canonical.CellFrame (atSpatial)
open private groupSpatialChart_measurePreserving
  from QG.Scalar.Integration.Splitting.RegisteredGroupChart

set_option autoImplicit false

/-- A sharp cut of the full labelled physical momentum is the same cut of
the base variable of the section representation. -/
theorem groupChart_cut (c : Constants) (k : ℕ) {B : Set Space3}
    (hB : MeasurableSet B) (u : Lp ℂ 2 (dm (k + 1))) :
    groupChart c k (groupSpatialCut c (k + 1) hB u) =
      QG.Scalar.Binding.BindingSourceFubini.indicatorL2 hB (groupChart c k u) := by
  let v := groupSpatialCut c (k + 1) hB u
  have h : ⇑v =ᵐ[dm (k + 1)] (groupSpatialEvent c (k + 1) B).indicator u :=
    hardModeCut_ae (groupSpatialEvent_measurable c (k + 1) hB) u
  have hCut := Measure.ae_ae_of_ae_prod
    ((groupSpatialChart_measurePreserving c k).quasiMeasurePreserving.ae_eq_comp h)
  apply Lp.ext
  filter_upwards [groupChart_ae c k v, groupChart_ae c k u, hCut,
    QG.Scalar.Binding.BindingSourceFubini.indicatorL2_ae hB (groupChart c k u)]
    with P hv hu hP hIndicator
  rw [hIndicator]
  have hMem (z : Shell k × Spins (k + 1)) :
      (atSpatial c P z.1, z.2) ∈ groupSpatialEvent c (k + 1) B ↔ P ∈ B := by
    change groupSpatialTotal c (atSpatial c P z.1, z.2) ∈ B ↔ _
    rw [groupSpatialTotal_eq, total_atSpatial]
  by_cases hBase : P ∈ B
  · rw [indicator_of_mem hBase]
    apply Lp.ext
    filter_upwards [hv, hu, hP] with z hv' hu' hz
    change v (atSpatial c P z.1, z.2) =
      (groupSpatialEvent c (k + 1) B).indicator u (atSpatial c P z.1, z.2) at hz
    rw [hv', hu', hz, indicator_of_mem ((hMem z).mpr hBase)]
  · rw [indicator_of_notMem hBase]
    apply Lp.ext
    filter_upwards [hv, hP, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := groupMeasure k)]
      with z hv' hz hZero
    change v (atSpatial c P z.1, z.2) =
      (groupSpatialEvent c (k + 1) B).indicator u (atSpatial c P z.1, z.2) at hz
    rw [hv', hz, hZero, indicator_of_notMem (fun h => hBase ((hMem z).mp h))]
    rfl

/-- At fixed spectator momenta the original signed phase acts pointwise
on the active momentum fibre, with the original spin label unchanged. -/
theorem groupChart_phase (c : Constants) {k n : ℕ} (w : Shell n)
    (π : SignedPhasePartition (k + 1 + n)) (t : ℝ) (u : Lp ℂ 2 (dm (k + 1))) :
    ∀ᵐ P ∂trialSpatialMeasure c, ∀ᵐ z ∂groupMeasure k,
      groupChart c k (groupActivePhase c w π t u) P z =
        signedPhaseFactor c π t (Fin.append (atSpatial c P z.1) w) * groupChart c k u P z := by
  let v := groupActivePhase c w π t u
  have hPhase := Measure.ae_ae_of_ae_prod
    ((groupSpatialChart_measurePreserving c k).quasiMeasurePreserving.ae_eq_comp
      (groupActivePhase_ae c w π t u))
  filter_upwards [groupChart_ae c k v, groupChart_ae c k u, hPhase] with P hv hu hP
  filter_upwards [hv, hu, hP] with z hv' hu' hz
  rw [hv', hu']
  exact hz

end QG.Scalar.Integration.RegisteredSplitting
