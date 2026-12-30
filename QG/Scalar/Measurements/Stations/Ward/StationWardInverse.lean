import QG.Scalar.Measurements.Stations.Rays.StationCutRestriction
import QG.Scalar.Measurements.Stations.Rays.StationCutIdentify
import QG.Scalar.Measurements.Stations.Rays.StationCutRiesz

/-! A bounded annular pairing in the energy norm gives an inverse-weighted amplitude. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private dual_vector from QG.Scalar.Fields.Operators.LabelDual
open private amplitude_congr from QG.Scalar.Geometry.Flow.ReadingFirst

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

@[reducible] local instance wardInverseRealInner : InnerProductSpace ℝ amplitudeSpace :=
  InnerProductSpace.rclikeToReal ℂ amplitudeSpace

theorem stationWardInverse (c : Constants) {z : Amp} (hz : Amplitude z)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ f, Annular f → |(pairAmp f z).im| ≤ M * normAmp (toEnergy c f)) :
    Amplitude (toAmp c z) := by
  let B := LinearMap.mul ℝ ℝ
  let X (f : Amp) : ℝ := -2 * (pairAmp f z).im
  have hSep {u v : ℝ} (he : ∀ w : ℝ, w = 1 → B u w = B v w) : u = v := by
    have hOne := he 1 rfl
    change u * 1 = v * 1 at hOne
    simpa only [mul_one] using hOne
  have hBound (f : Amp) (hf : Annular f) : ‖X f‖ ≤ (2*M) * normAmp (toEnergy c f) := by
    rw [Real.norm_eq_abs]
    change |-2 * (pairAmp f z).im| ≤ (2*M) * normAmp (toEnergy c f)
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h f hf) (by norm_num)
  have hRead (w : ℝ) (hw : w = 1) : ∃ v : Amp, Amplitude v ∧
      ∀ f, Annular f → B (X f) w = -2 * (pairAmp f v).im := by
    subst w
    exact ⟨z, hz, fun f _ => show X f * 1 = X f from mul_one _⟩
  obtain ⟨P, _, hP⟩ := stationCutRestriction c B (fun w => w = 1) hSep X
    (mul_nonneg (by norm_num) hM) hBound hRead
  let Q : amplitudeSpace →L[ℝ] ℝ := (-(2:ℝ)⁻¹) • P
  obtain ⟨v, _, hDual⟩ := dual_vector Q
  let y : amplitudeSpace := Complex.I • v
  obtain ⟨hy, hyPoint⟩ := Fields.flight_frame_rep y
  have hZRep : frameRep (amplitudePoint hz).val =ᵐ[volume] z := frameRep_ampLp hz
  have hEval (f : Amp) (hf : Annular f) :
      Q (amplitudePoint (stationAnnularEnergy c hf).1) = (pairAmp f z).im := by
    change (-(2:ℝ)⁻¹) * P (amplitudePoint (stationAnnularEnergy c hf).1) = _
    rw [hP f hf]
    dsimp only [X]
    ring
  have hPair (g : Amp) (hg : Annular g) :
      (pairAmp g (toAmp c (frameRep (amplitudePoint hz).val))).im =
        (pairAmp g (frameRep y.val)).im := by
    let w := amplitudePoint hg.1
    have hPoint : amplitudePoint (stationAnnularEnergy c (stationAnnularAmp c hg)).1 = w := by
      apply Subtype.ext
      change ampLp (toEnergy c (toAmp c g)) = ampLp g
      rw [stationCutUndo c hg]
    have hAnnular := hEval (toAmp c g) (stationAnnularAmp c hg)
    rw [hPoint] at hAnnular
    calc
      _ = (pairAmp (toAmp c g) z).im := by
        rw [stationCutPairSwap]
        exact congrArg Complex.im (realFrame_pair_congr EventuallyEq.rfl hZRep)
      _ = Q w := hAnnular.symm
      _ = ⟪v, w⟫_ℝ := (hDual w).symm
      _ = (⟪w, y⟫_ℂ).im := by
        change (⟪v, w⟫_ℂ).re = (⟪w, Complex.I • v⟫_ℂ).im
        rw [inner_smul_right (𝕜 := ℂ) w v Complex.I, Complex.I_mul_im]
        exact (congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) v w)).symm.trans (Complex.conj_re _)
      _ = _ := by
        conv_lhs => rw [← hyPoint]
        exact congrArg Complex.im (amplitudePoint_inner hg.1 hy)
  obtain ⟨hw, hPoint⟩ := stationCutIdentify (y := amplitudePoint hz) c hy hPair
  have hUndo := stationCutRepresentative c hw
  rw [hPoint] at hUndo
  have hWeighted : toAmp c (frameRep (amplitudePoint hz).val) =ᵐ[volume] toAmp c z :=
    hZRep.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
  exact amplitude_congr (hUndo.symm.trans hWeighted) hy

end QG.Scalar.Measurements.Stations
