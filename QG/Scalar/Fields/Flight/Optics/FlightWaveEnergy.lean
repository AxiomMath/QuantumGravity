import QG.Scalar.Fields.Flight.Optics.FlightForwardFlux
import QG.Scalar.Measurements.Stations.Waves.StationWaveForcedCut
import QG.Scalar.Measurements.Stations.Waves.StationWaveFuture

/-! A uniform forward estimate for the full graph flux of a forced wave. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveBall_mem stationWaveBall_face from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

set_option autoImplicit false

theorem flight_wave_energy {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0:ℝ), ∀ {R : ℝ}, 0 < R → ∀ {u v : ℝ × ℝ → ℝ},
      StationWaveControl R 0 B 0 u v → ∀ (m : ModeIndex) (Y f : ℝ × ℝ → ℝ),
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 →
        ContDiffAt ℝ 2 Y p ∧ stationWaveResidual (stationWavePotential id u v m) Y p = f p) →
      (∀ s ∈ Icc 0 R, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0) → ContDiff ℝ 1 f →
      let E := stationWaveDensity (stationWaveMass id u m) Y
      let flux := fun r => E (R-r,r) + stationWaveFlux Y (R-r,r)
      IntervalIntegrable flux volume 0 R ∧
      (∫ r in (0:ℝ)..R, flux r) ≤ C * ((∫ r in (0:ℝ)..R, E (0,r)) +
        2 * ∫ t in (0:ℝ)..R, ∫ r in (0:ℝ)..R, (f (t,r))^2) := by
  obtain ⟨L, hL, hCoeff⟩ := stationWavePotential_bounds hB 0
  have hLpos := zero_lt_one.trans_le hL
  let A := L + 1 + 2 * L^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨Real.exp (A*B), Real.exp_pos _, ?_⟩
  intro R hR u v hBox m Y f hY hAxis hf E flux
  let S := seedMasterGraphTriangle 1 R
  let W := stationWaveMass id u m
  let V := stationWavePotential id u v m
  let F := stationWaveFlux Y
  let P (p : ℝ × ℝ) := ∫ t in p.1..R, (f (t,p.2))^2
  obtain ⟨hP, hP₀, hPt, hCostCut⟩ := stationWaveFuture hR hf
  have hRB : R ≤ B := (hBox.bounds (0,R) le_rfl (by simp) hR.le).1
  have hPhysical (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) :=
    hY p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2 hx
  have hW (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) := by
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
    obtain ⟨hu, hv⟩ := hBox.regular p ht htx hx.le
    obtain ⟨hxB, hk, hkB, hJets⟩ := hBox.bounds p ht htx hx.le
    exact hCoeff m id u v p contDiffAt_id hu hv hx hxB hk hkB hJets
  have hMassNonneg (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) : 0 ≤ W p :=
    zero_le_one.trans (hW p hp hx).2.2.1
  have hY₁ (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 Y p := by
    rcases hp.1.1.eq_or_lt with hx | hx
    · obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
      rw [show p = (p.1,0) from Prod.ext rfl hx.symm]
      exact (hAxis p.1 ⟨ht, by linarith only [htx,hx]⟩).1
    · exact (hPhysical p hp hx).1.of_le (by norm_num)
  let k (p : ℝ × ℝ) := p.2^2 + angular m * (1 + p.2^2 * u p)
  have hu : ContinuousOn u S := fun p hp =>
    (hBox.regular p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2 hp.1.1).1
      |>.continuousAt.continuousWithinAt
  have hk : ContinuousOn k S := (continuous_snd.continuousOn.pow 2).add
    (continuousOn_const.mul (continuousOn_const.add ((continuous_snd.continuousOn.pow 2).mul hu)))
  have hkW (p : ℝ × ℝ) (_ : p ∈ S) (hx : 0 < p.2) : k p = p.2^2 * W p := by
    dsimp only [k, W, stationWaveMass, id]
    field_simp
  obtain ⟨E₀, F₀, hE₀, hF₀, hFaxis, hMatch⟩ :=
    stationWaveAxis hR W Y k hk hkW hY₁ (fun s hs => (hAxis s hs).2)
  have hGraph (r : ℝ) (hr : r ∈ Ioc 0 R) : 0 ≤ E (R-r,r) + F (R-r,r) := by
    have hp := stationWaveBall_face hr
    have hPos := hMassNonneg _ hp hr.1
    change 0 ≤ stationWaveDensity W Y (R-r,r) + stationWaveFlux Y (R-r,r)
    rw [stationWaveCurrent_trace W R r (hY₁ _ hp).differentiableAt_one]
    positivity
  have hLower (p : ℝ × ℝ) : W p * (Y p)^2 ≤ E p := by
    unfold E stationWaveDensity
    nlinarith only [sq_nonneg (angularSliceDeriv Y p), sq_nonneg (radialSliceDeriv Y p)]
  have hForcing (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) :
      angularSliceDeriv E p + radialSliceDeriv F p ≤ A * E p - 2 * angularSliceDeriv P p := by
    obtain ⟨hw, _, hwOne, _, hwTime, hGap, _⟩ := hW p hp hx
    obtain ⟨hy, hEq⟩ := hPhysical p hp hx
    have hYsq : (Y p)^2 ≤ E p := by
      have hMass : (Y p)^2 ≤ W p * (Y p)^2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hwOne (sq_nonneg (Y p))
      exact hMass.trans (hLower p)
    have hGapSq : (W p - V p)^2 ≤ L^2 :=
      sq_le_sq.mpr (hGap.trans_eq (abs_of_nonneg hLpos.le).symm)
    have hErr : ((W p - V p) * Y p)^2 ≤ L^2 * E p := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hGapSq (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hYsq (sq_nonneg _))
    have hRes : stationWaveResidual W Y p = f p + (W p - V p) * Y p := by
      rw [← hEq]
      simp only [stationWaveResidual]
      ring
    have hAbs := stationWaveCurrent_bound hw hy hLpos.le (hMassNonneg p hp hx) hwTime
    have hAbs' : |angularSliceDeriv E p + radialSliceDeriv F p| ≤ A * E p + 2 * (f p)^2 := by
      refine hAbs.trans ?_
      rw [hRes]
      dsimp only [A]
      nlinarith only [hErr, sq_nonneg (f p - (W p - V p) * Y p)]
    rw [hPt p]
    linarith only [(abs_le.mp hAbs').2]
  have hForward := flight_forward_flux hR hA (show (0:ℝ) ≤ 2 by norm_num)
    E F E₀ F₀ P hE₀ hF₀ hFaxis hMatch
    (fun p hp hx =>
      have hCurrent := stationWaveCurrent (hW p hp hx).1 (hPhysical p hp hx).1
      ⟨hCurrent.1, hCurrent.2.1⟩)
    hGraph hP
    (fun p hp => ⟨hP₀ p (by linarith only [(stationWaveBall_mem hp).2, hp.1.1]),
      by rw [hPt]; exact neg_nonpos.mpr (sq_nonneg _)⟩)
    hForcing
  have hCutNonneg : 0 ≤ ∫ r in (0:ℝ)..R, E (0,r) := by
    rw [intervalIntegral.integral_of_le hR.le]
    apply setIntegral_nonneg measurableSet_Ioc
    intro r hr
    have hp : (0,r) ∈ S := ⟨Ioc_subset_Icc_self hr, le_rfl,
      mul_nonneg zero_le_one (sub_nonneg.mpr hr.2)⟩
    exact (mul_nonneg (hMassNonneg (0,r) hp hr.1) (sq_nonneg _)).trans (hLower (0,r))
  have hPCutNonneg : 0 ≤ ∫ r in (0:ℝ)..R, P (0,r) :=
    intervalIntegral.integral_nonneg hR.le (fun r _ => hP₀ (0,r) hR.le)
  refine ⟨hForward.1, ?_⟩
  rw [← hCostCut]
  exact hForward.2.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRB hA))
    (add_nonneg hCutNonneg (mul_nonneg (by norm_num) hPCutNonneg)))

end QG.Scalar.Fields
