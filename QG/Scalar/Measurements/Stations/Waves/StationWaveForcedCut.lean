import QG.Scalar.Measurements.Stations.Waves.StationWaveForced
import QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-! The uniform forced cut estimate for the physical wave potential. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveBall_mem stationWaveBall_face from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

set_option autoImplicit false

/-- A future primitive of the squared forcing controls the cut displacement
with the full squared degree weight. -/
theorem stationWaveForcedCut {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0:ℝ), ∀ {R : ℝ}, 0 < R → ∀ {u v : ℝ × ℝ → ℝ},
      StationWaveControl R 0 B 0 u v → ∀ (m : ModeIndex) (Y f P : ℝ × ℝ → ℝ),
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 →
        ContDiffAt ℝ 2 Y p ∧ stationWaveResidual (stationWavePotential id u v m) Y p = f p) →
      (∀ s ∈ Icc 0 R, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0) →
      (∀ x ∈ Ioc 0 R, Y (R-x,x) = 0) →
      ContDiff ℝ 1 P → (∀ p, p.1 ≤ R → 0 ≤ P p) →
      (∀ p, angularSliceDeriv P p = -(f p)^2) →
      (1+(m.degree:ℝ))^2 * (∫ x in (0:ℝ)..R, (Y (0,x))^2) ≤
        C * ∫ x in (0:ℝ)..R, P (0,x) := by
  obtain ⟨L, hL, hCoeff⟩ := stationWavePotential_bounds hB 0
  have hLpos := zero_lt_one.trans_le hL
  let A := L + 1 + 2 * L^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨L * (2 * Real.exp (A*B)), by positivity, ?_⟩
  intro R hR u v hBox m Y f P hY hAxis hTrace hP hP₀ hPt
  let S := seedMasterGraphTriangle 1 R
  let W := stationWaveMass id u m
  let V := stationWavePotential id u v m
  let deg := 1 + (m.degree:ℝ)
  let E := stationWaveDensity W Y
  let F := stationWaveFlux Y
  have hRB : R ≤ B := (hBox.bounds (0,R) le_rfl (by simp) hR.le).1
  have hPhysical (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) :=
    hY p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2 hx
  have hW (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) := by
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
    obtain ⟨hu, hv⟩ := hBox.regular p ht htx hx.le
    obtain ⟨hxB, hk, hkB, hJets⟩ := hBox.bounds p ht htx hx.le
    exact hCoeff m id u v p contDiffAt_id hu hv hx hxB hk hkB hJets
  have hY₁ (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 Y p := by
    rcases hp.1.1.eq_or_lt with hx | hx
    · obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
      rw [show p = (p.1,0) from Prod.ext rfl hx.symm]
      exact (hAxis p.1 ⟨ht, by linarith only [htx,hx]⟩).1
    · exact (hPhysical p hp hx).1.of_le (by norm_num)
  let k (p : ℝ × ℝ) := p.2^2 + angular m * (1 + p.2^2 * u p)
  have hu : ContinuousOn u S := fun p hp =>
    (hBox.regular p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2
      hp.1.1).1.continuousAt.continuousWithinAt
  have hk : ContinuousOn k S := (continuous_snd.continuousOn.pow 2).add
    (continuousOn_const.mul (continuousOn_const.add ((continuous_snd.continuousOn.pow 2).mul hu)))
  have hkW (p : ℝ × ℝ) (_ : p ∈ S) (hx : 0 < p.2) : k p = p.2^2 * W p := by
    dsimp only [k, W, stationWaveMass, id]
    field_simp
  obtain ⟨E₀, F₀, hE₀, hF₀, hFaxis, hMatch⟩ :=
    stationWaveAxis hR W Y k hk hkW hY₁ (fun s hs => (hAxis s hs).2)
  have hZeroFlux (x : ℝ) (hx : x ∈ Ioc 0 R) : E (R-x,x) + F (R-x,x) = 0 := by
    have hy := (hY₁ _ (stationWaveBall_face hx)).differentiableAt_one
    have hline : DifferentiableAt ℝ (fun y : ℝ => (R-y,y)) x :=
      ((differentiableAt_const _).sub differentiableAt_id).prodMk differentiableAt_id
    have hdiff : DifferentiableAt ℝ (fun y => Y (R-y,y)) x :=
      hy.comp (f := fun y : ℝ => (R-y,y)) x hline
    have hzero : HasDerivWithinAt (fun y => Y (R-y,y)) 0 (Ioc 0 R) x :=
      (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr_of_mem hTrace hx
    have hUnique := uniqueDiffOn_Ioc (0:ℝ) R x hx
    have hd : deriv (fun y => Y (R-y,y)) x = 0 :=
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hUnique).symm.trans (hzero.derivWithin hUnique)
    dsimp only [E, F]
    rw [stationWaveCurrent_trace W R x hy, hd, hTrace x hx]
    simp
  have hLower (p : ℝ × ℝ) : W p * (Y p)^2 ≤ E p := by
    unfold E stationWaveDensity
    nlinarith only [sq_nonneg (angularSliceDeriv Y p), sq_nonneg (radialSliceDeriv Y p)]
  have hForcing (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) :
      2 * angularSliceDeriv P p - A * E p ≤ angularSliceDeriv E p + radialSliceDeriv F p := by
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
    have hAbs := stationWaveCurrent_bound hw hy hLpos.le (zero_le_one.trans hwOne) hwTime
    have hAbs' : |angularSliceDeriv E p + radialSliceDeriv F p| ≤ A * E p + 2 * (f p)^2 := by
      refine hAbs.trans ?_
      rw [hRes]
      dsimp only [A]
      nlinarith only [hErr, sq_nonneg (f p - (W p - V p) * Y p)]
    rw [hPt p]
    linarith only [(abs_le.mp hAbs').1]
  have hForced := stationWaveForced hR hA (show (0:ℝ) ≤ 2 by norm_num)
    E F E₀ F₀ P hE₀ hF₀ hFaxis hMatch
    (fun p hp hx =>
      have hCurrent := stationWaveCurrent (hW p hp hx).1 (hPhysical p hp hx).1
      ⟨hCurrent.1, hCurrent.2.1⟩)
    hZeroFlux hP
    (fun p hp => ⟨hP₀ p (by linarith only [(stationWaveBall_mem hp).2, hp.1.1]),
      by rw [hPt]; exact neg_nonpos.mpr (sq_nonneg _)⟩) hForcing
  have hMap : MapsTo (fun x : ℝ => ((0:ℝ),x)) (Icc 0 R) S :=
    fun _ hx => ⟨hx, le_rfl, mul_nonneg zero_le_one (sub_nonneg.mpr hx.2)⟩
  have hCut : IntervalIntegrable (fun x => E (0,x)) volume 0 R := by
    have hc := hE₀.comp (continuous_const.prodMk continuous_id).continuousOn hMap
    refine (hc.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    rw [uIoc_of_le hR.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hMatch (0,x) (hMap (Ioc_subset_Icc_self hx)) hx.1).1
  have hYSq : IntervalIntegrable (fun x => (Y (0,x))^2) volume 0 R := by
    have hc : ContinuousOn Y S := fun p hp => (hY₁ p hp).continuousAt.continuousWithinAt
    exact ((hc.comp (continuous_const.prodMk continuous_id).continuousOn hMap).pow 2)
      |>.intervalIntegrable_of_Icc hR.le
  have hPCut : 0 ≤ ∫ x in (0:ℝ)..R, P (0,x) :=
    intervalIntegral.integral_nonneg hR.le (fun x _ => hP₀ (0,x) hR.le)
  change deg^2 * (∫ x in (0:ℝ)..R, (Y (0,x))^2) ≤ _
  calc
    _ ≤ L * ∫ x in (0:ℝ)..R, E (0,x) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le (hYSq.const_mul _) (hCut.const_mul _)
      intro x hx
      have hp := hMap (Ioo_subset_Icc_self hx)
      have hScale := (hW (0,x) hp hx.1).2.2.2.1
      exact (mul_le_mul_of_nonneg_right hScale (sq_nonneg _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLower (0,x)) hLpos.le)
    _ ≤ L * ((2 * Real.exp (A*R)) * ∫ x in (0:ℝ)..R, P (0,x)) :=
      mul_le_mul_of_nonneg_left hForced hLpos.le
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRB hA))
          (show (0:ℝ) ≤ 2 by norm_num)) hLpos.le) hPCut

end QG.Scalar.Measurements.Stations
