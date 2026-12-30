import QG.Scalar.Fields.Flight.Optics.FlightWaveEnergy

/-! Bound the characteristic derivative of the retarded field from the forcing. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff Interval

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

theorem flight_retarded_energy {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0:ℝ), ∀ {R : ℝ}, 0 < R → ∀ {u v : ℝ × ℝ → ℝ},
      StationWaveControl R 0 B 0 u v → ∀ (m : ModeIndex) (Y f : ℝ × ℝ → ℝ),
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 →
        ContDiffAt ℝ 2 Y p ∧ stationWaveResidual (stationWavePotential id u v m) Y p = f p) →
      (∀ s ∈ Icc 0 R, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0) →
      (∀ x ∈ Ioc 0 R, Y (0,x) = 0 ∧ stationWaveTime Y 1 (0,x) = 0) →
      ContDiff ℝ 1 f →
      let k := fun r => Y (R-r,r)
      (∀ r ∈ Icc 0 R, ContDiffAt ℝ 1 k r) ∧ k 0 = 0 ∧ k R = 0 ∧
      (∫ r in (0:ℝ)..R, (deriv k r)^2) ≤
        C * ∫ t in (0:ℝ)..R, ∫ r in (0:ℝ)..R, (f (t,r))^2 := by
  obtain ⟨C, hC, hEnergy⟩ := flight_wave_energy hB
  refine ⟨2*C, mul_pos (by norm_num) hC, ?_⟩
  intro R hR u v hBox m Y f hY hAxis hBase hf k
  let W := stationWaveMass id u m
  let E := stationWaveDensity W Y
  let flux (r : ℝ) := E (R-r,r) + stationWaveFlux Y (R-r,r)
  have hFace (r : ℝ) (hr : r ∈ Ioc 0 R) : ContDiffAt ℝ 1 Y (R-r,r) :=
    (hY (R-r,r) (sub_nonneg.mpr hr.2) (by simp) hr.1).1.of_le (by norm_num)
  have hk (r : ℝ) (hr : r ∈ Icc 0 R) : ContDiffAt ℝ 1 k r := by
    have hLine : ContDiff ℝ 1 (fun s : ℝ => (R-s,s)) :=
      (contDiff_const.sub contDiff_id).prodMk contDiff_id
    apply ContDiffAt.comp r ?_ hLine.contDiffAt
    rcases hr.1.eq_or_lt with hZero | hPos
    · rw [← hZero, sub_zero]
      exact (hAxis R ⟨hR.le, le_rfl⟩).1
    · exact hFace r ⟨hPos, hr.2⟩
  refine ⟨hk, ?_, ?_, ?_⟩
  · simpa only [k, sub_zero] using (hAxis R ⟨hR.le, le_rfl⟩).2
  · simpa only [k, sub_self] using (hBase R ⟨hR, le_rfl⟩).1
  obtain ⟨hFluxInt, hEnergyBound⟩ := hEnergy hR hBox m Y f hY hAxis hf
  have hCutPoint (r : ℝ) (hr : r ∈ Ioc 0 R) : E (0,r) = 0 := by
    have hYAt := (hY (0,r) le_rfl (by simpa only [zero_add] using hr.2) hr.1).1
    have hDiff : DifferentiableAt ℝ (fun s => Y (0,s)) r :=
      (hYAt.differentiableAt (by norm_num)).comp r
        ((differentiableAt_const (c := (0:ℝ))).prodMk differentiableAt_id)
    have hZeroD : HasDerivWithinAt (fun s => Y (0,s)) 0 (Ioc 0 R) r :=
      (hasDerivAt_const r (0:ℝ)).hasDerivWithinAt.congr_of_mem
        (fun s hs => (hBase s hs).1) hr
    have hUnique := uniqueDiffOn_Ioc (0:ℝ) R r hr
    have hRadial : radialSliceDeriv Y (0,r) = 0 :=
      (hDiff.hasDerivAt.hasDerivWithinAt.derivWithin hUnique).symm.trans (hZeroD.derivWithin hUnique)
    have hTime : angularSliceDeriv Y (0,r) = 0 := by
      simpa only [stationWaveTime, iteratedDeriv_one, angularSliceDeriv] using (hBase r hr).2
    simp [E, stationWaveDensity, hRadial, hTime, (hBase r hr).1]
  have hCut : (∫ r in (0:ℝ)..R, E (0,r)) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..R, (0:ℝ) := by
        apply intervalIntegral.integral_congr_ae
        exact Eventually.of_forall fun r hr => hCutPoint r
          (by simpa only [uIoc_of_le hR.le] using hr)
      _ = 0 := intervalIntegral.integral_zero
  have hDerivCont : ContinuousOn (deriv k) (Icc 0 R) := fun r hr =>
    ((hk r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hDerivInt : IntervalIntegrable (fun r => (deriv k r)^2) volume 0 R :=
    (hDerivCont.pow 2).intervalIntegrable_of_Icc hR.le
  have hAngular : 0 ≤ angular m := by unfold angular; positivity
  have hCompare : (∫ r in (0:ℝ)..R, (deriv k r)^2) ≤ ∫ r in (0:ℝ)..R, flux r := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le hDerivInt hFluxInt
    intro r hr
    have hCoeff : 0 ≤ 1 + r^2*u (R-r,r) :=
      (inv_nonneg.mpr (zero_le_one.trans hB)).trans
        (hBox.bounds (R-r,r) (sub_nonneg.mpr hr.2.le) (by simp) hr.1.le).2.1
    have hMass : 0 ≤ W (R-r,r) :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg hAngular hCoeff) (sq_nonneg r))
    change (deriv k r)^2 ≤ stationWaveDensity W Y (R-r,r) + stationWaveFlux Y (R-r,r)
    rw [stationWaveCurrent_trace W R r (hFace r ⟨hr.1, hr.2.le⟩).differentiableAt_one]
    exact le_add_of_nonneg_right (mul_nonneg hMass (sq_nonneg _))
  change (∫ r in (0:ℝ)..R, flux r) ≤ C * ((∫ r in (0:ℝ)..R, E (0,r)) +
    2 * ∫ t in (0:ℝ)..R, ∫ r in (0:ℝ)..R, (f (t,r))^2) at hEnergyBound
  rw [hCut, zero_add, ← mul_assoc, mul_comm C 2] at hEnergyBound
  exact hCompare.trans hEnergyBound

end QG.Scalar.Fields
