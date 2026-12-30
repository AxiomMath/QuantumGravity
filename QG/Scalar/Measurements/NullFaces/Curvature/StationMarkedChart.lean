import QG.Scalar.Measurements.NullFaces.Curvature.StationShiftFields
import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

/-! Transport of marked Bondi fields and their affine clock. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Canonical.Null
open QG.ScalarModel.Null (QuotientPoint radialMap polarFrame)
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Matching chart germs preserve the fields and positive strictness at the marked face. -/
theorem stationMarkedChart {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b : ℝ} {z : Label} (D E : Canonical.Null.Diamond e b z)
    (hr : D.rim = E.rim)
    (hq : ∀ r ∈ Ioc 0 D.rim, D.q =ᶠ[𝓝 (0,r)] E.q) :
    (∀ r ∈ Ioc 0 D.rim, D.k =ᶠ[𝓝 (0,r)] E.k ∧
      D.V =ᶠ[𝓝 (0,r)] E.V ∧ D.φ =ᶠ[𝓝 (0,r)] E.φ) ∧
    EqOn D.affine E.affine (Icc 0 D.rim) ∧ D.B = E.B ∧
    ∀ C : ℝ, Canonical.Null.Strict D C true → Canonical.Null.Strict E C true := by
  have hMarked (r : ℝ) : r ∈ Ioc 0 D.rim ↔ r ∈ Ioc 0 E.rim := by rw [hr]
  have hFields (r : ℝ) (hDr : r ∈ Ioc 0 D.rim) :
      D.k =ᶠ[𝓝 (0,r)] E.k ∧ D.V =ᶠ[𝓝 (0,r)] E.V ∧ D.φ =ᶠ[𝓝 (0,r)] E.φ := by
    have shifted : D.q =ᶠ[𝓝 (0,r)] fun p => E.q (p.1+0,p.2) := by
      simpa only [add_zero, Prod.mk.eta] using hq r hDr
    simpa only [add_zero, Prod.mk.eta] using stationShiftFields D E (a := (0,r)) (s := 0)
      (D.chart.2.1 hDr) (by simpa only [add_zero] using E.chart.2.1 ((hMarked r).mp hDr)) shifted
  have hAffine : EqOn D.affine E.affine (Icc 0 D.rim) := by
    intro r hR
    have hECont : ContinuousOn E.affine (Icc 0 D.rim) := by
      rw [hr]
      exact E.affineClock.1
    have hCont : ContinuousOn (D.affine - E.affine) (Icc 0 r) :=
      (D.affineClock.1.sub hECont).mono (Icc_subset_Icc_right hR.2)
    have hDeriv (s : ℝ) (hs : s ∈ Ioo 0 r) : HasDerivAt (D.affine - E.affine) 0 s := by
      have hsD : s ∈ Ioc 0 D.rim := ⟨hs.1, hs.2.le.trans hR.2⟩
      have hD := (D.chart.2.2.2 (0,s) (D.chart.2.1 hsD)).2.2.2.1 rfl
      have hE := (E.chart.2.2.2 (0,s) (E.chart.2.1 ((hMarked s).mp hsD))).2.2.2.1 rfl
      simpa only [(hFields s hsD).1.eq_of_nhds, sub_self] using hD.sub hE
    have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.1 hCont hDeriv
      (continuous_const.intervalIntegrable 0 r)
    apply sub_eq_zero.mp
    simpa [Pi.sub_apply, D.ends.1, E.ends.1] using hIntegral.symm
  have hEnd : D.B = E.B := by
    calc
      D.B = D.affine D.rim := D.ends.2.1.symm
      _ = E.affine D.rim := hAffine ⟨D.regular.2.2.2.2.2.1.le, le_rfl⟩
      _ = E.B := by rw [hr, E.ends.2.1]
  refine ⟨hFields, hAffine, hEnd, ?_⟩
  intro C hStrict
  refine ⟨hStrict.1, ?_⟩
  intro r hrE
  have hrD := (hMarked r).mpr hrE
  obtain ⟨hk, hV, hφ⟩ := hFields r hrD
  have hRadial : Tendsto (fun s : ℝ => ((0 : ℝ),s)) (𝓝 r) (𝓝 (0,r)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hTime : Tendsto (fun s : ℝ => (s,r)) (𝓝 0) (𝓝 (0,r)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hφr : φr D r = φr E r := (hφ.comp_tendsto hRadial).deriv_eq
  have hφu : φu D r = φu E r := (hφ.comp_tendsto hTime).deriv_eq
  simpa only [lowW, c₁, polarM, polarC, polarG, polarW, hk.eq_of_nhds, hV.eq_of_nhds, hφr, hφu]
    using hStrict.2 r hrD

end QG.Scalar.Measurements.Stations
