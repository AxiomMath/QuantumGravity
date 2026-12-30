import QG.Scalar.Geometry.Flow.ReadingFirst
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes
import QG.Scalar.Geometry.Normalization.EpochProjection

/-! Annular energy conversions and their transpose for the station pairing. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private pair_toAmp_left from QG.Scalar.Geometry.Flow.ReadingFirst
open private annular_toEnergy pair_toEnergy_left from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

set_option autoImplicit false

theorem stationAnnularAmp (c : Constants) {f : Amp} (hf : Annular f) :
    Annular (toAmp c f) := by
  have hAmplitude := Geometry.annular_toAmp (c := c) hf
  obtain ⟨_, hSmooth, a, b, ha, hab, hZero⟩ := hf
  have hAmpZero (k : Space3) (hk : ‖k‖ ∉ Icc a b) : toAmp c f k = 0 := by
    simp only [toAmp, weightedAmp, hZero k hk, smul_zero]
  refine ⟨hAmplitude, ?_, a, b, ha, hab, hAmpZero⟩
  intro i m
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with p hp
    exact congrFun (hAmpZero p (fun h => (mem_ball_zero_iff.mp hp).not_ge h.1)) i
  · have hPositive := mul_pos c.quantum (norm_pos_iff.mpr hk)
    have hWeight : ContDiffAt ℝ m (fun p : Space3 => Real.sqrt (c.hbar * ‖p‖)) k :=
      (contDiffAt_const.mul (contDiffAt_norm ℝ hk)).sqrt hPositive.ne'
    change ContDiffAt ℝ m (fun p => (Real.sqrt (c.hbar * ‖p‖))⁻¹ • f p i) k
    exact (hWeight.inv (Real.sqrt_pos.mpr hPositive).ne').smul (hSmooth i m).contDiffAt

theorem stationAnnularEnergy (c : Constants) {f : Amp} (hf : Annular f) :
    Annular (toEnergy c f) :=
  annular_toEnergy c hf

private theorem cutUndo_apply (c : Constants) (f : Amp) {k : Space3} (hk : k ≠ 0) :
    toEnergy c (toAmp c f) k = f k :=
  smul_inv_smul₀ (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne' (f k)

theorem stationCutUndo (c : Constants) {f : Amp} (hf : Annular f) :
    toEnergy c (toAmp c f) = f := by
  funext k
  by_cases hk : k = 0
  · subst k
    obtain ⟨a, b, ha, _, hZero⟩ := hf.2.2
    have hOrigin : f 0 = 0 := hZero 0 (fun h => ha.not_ge (by simpa using h.1))
    simp only [toEnergy, toAmp, weightedAmp, hOrigin, smul_zero]
  · exact cutUndo_apply c f hk

-- Almost-everywhere cancellation suffices for the pairing. The station interface
-- also requires `Annular f` and `Amplitude z`.
set_option linter.unusedVariables false in
theorem stationCutPair (c : Constants) {f z : Amp} (hf : Annular f) (hz : Amplitude z) :
    pairAmp (toEnergy c f) (toAmp c z) = pairAmp f z := by
  have hUndo : toEnergy c (toAmp c z) =ᵐ[volume] z := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    exact cutUndo_apply c z hk
  rw [pair_toEnergy_left]
  exact realFrame_pair_congr EventuallyEq.rfl hUndo

theorem stationCutPairSwap (c : Constants) (f z : Amp) :
    pairAmp f (toAmp c z) = pairAmp (toAmp c f) z :=
  (pair_toAmp_left c f z).symm

end QG.Scalar.Measurements.Stations
