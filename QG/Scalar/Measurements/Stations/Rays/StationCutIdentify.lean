import QG.Scalar.Measurements.Stations.Rays.StationCutSynthesis
import QG.Scalar.Measurements.Stations.Rays.StationCutExtend

/-! Recover the energy representative from its annular skew readings. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

open private weighted_amp_of_bound weighted_amp_pair
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private annular_weight_away energyRoot_contDiffAt from QG.Scalar.Fields.Reconstruction.ReconstructRank
open private amplitude_congr from QG.Scalar.Geometry.Flow.ReadingFirst

set_option autoImplicit false

theorem stationCutIdentify (c : Constants) {y : amplitudeSpace} {v : Amp}
    (hv : Amplitude v)
    (h : ∀ f, Annular f →
      (pairAmp f (toAmp c (frameRep y.val))).im = (pairAmp f v).im) :
    ∃ hw : Amplitude (toEnergy c v), amplitudePoint hw = y := by
  obtain ⟨hy, _⟩ := Fields.flight_frame_rep y
  let p (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  let ψ (k : Space3) := (1 + p k)⁻¹
  let χ (k : Space3) := p k * ψ k
  have hp (k : Space3) : 0 ≤ p k := Real.sqrt_nonneg _
  have hden (k : Space3) : 0 < 1 + p k :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (hp k))
  have hψPos (k : Space3) : 0 < ψ k := inv_pos.mpr (hden k)
  have hpMeas : Measurable p := by dsimp only [p]; fun_prop
  have hψMeas : Measurable ψ := (measurable_const.add hpMeas).inv
  have hχMeas : Measurable χ := hpMeas.mul hψMeas
  have hψBound (k : Space3) : |ψ k| ≤ 1 := by
    rw [abs_of_pos (hψPos k)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (hp k))
  have hχBound (k : Space3) : |χ k| ≤ 1 := by
    change |p k * (1 + p k)⁻¹| ≤ 1
    rw [← div_eq_mul_inv, abs_of_nonneg (div_nonneg (hp k) (hden k).le)]
    exact (div_le_one (hden k)).mpr (le_add_of_nonneg_left zero_le_one)
  have hWeight (a : Amp) : toEnergy c (weightedAmp a ψ) = weightedAmp a χ := by
    funext k
    exact smul_smul (p k) (ψ k) (a k)
  let Y := weightedAmp (frameRep y.val) ψ
  let V := weightedAmp v χ
  have hY : Amplitude Y := weighted_amp_of_bound hy hψMeas zero_le_one hψBound
  have hV : Amplitude V := weighted_amp_of_bound hv hχMeas zero_le_one hχBound
  have hPair (f : Amp) (hf : Annular f) : (pairAmp f Y).im = (pairAmp f V).im := by
    have hfψ : Annular (weightedAmp f ψ) :=
      annular_weight_away hf fun m k hk =>
        (contDiffAt_const.add (energyRoot_contDiffAt c m hk)).inv (hden k).ne'
    have he := h (toEnergy c (weightedAmp f ψ)) (stationAnnularEnergy c hfψ)
    rw [stationCutPair c hfψ hy, hWeight f, weighted_amp_pair ψ f (frameRep y.val),
      weighted_amp_pair χ f v] at he
    exact he
  have hNorm : normAmp (Y - V) ≤ 0 := by
    apply normAmp_le_of_annular_im_bound (amplitude_sub hY hV) le_rfl
    intro f hf
    have he : (pairAmp Y f).im = (pairAmp V f).im := by
      rw [← pair_conj f Y, ← pair_conj f V, Complex.conj_im, Complex.conj_im, hPair f hf]
    rw [Dirichlet.pair_sub_left hY hV hf.1, Complex.sub_im, he, sub_self, abs_zero, zero_mul]
  rw [← ampLp_norm (amplitude_sub hY hV), ampLp_sub hY hV] at hNorm
  have hLp : ampLp Y = ampLp V := sub_eq_zero.mp (norm_le_zero_iff.mp hNorm)
  have hRep := frameRep_ampLp hV
  rw [← hLp] at hRep
  have hBoundedEq : Y =ᵐ[volume] V := (frameRep_ampLp hY).symm.trans hRep
  have hEnergy : frameRep y.val =ᵐ[volume] toEnergy c v := by
    filter_upwards [hBoundedEq] with k hk
    change weightedAmp (frameRep y.val) ψ k = weightedAmp v χ k at hk
    rw [← hWeight v] at hk
    change ψ k • frameRep y.val k = p k • (ψ k • v k) at hk
    rw [smul_comm (p k) (ψ k)] at hk
    change frameRep y.val k = p k • v k
    simpa only [inv_smul_smul₀ (hψPos k).ne'] using
      congrArg (fun a => (ψ k)⁻¹ • a) hk
  have hw : Amplitude (toEnergy c v) := amplitude_congr hEnergy hy
  refine ⟨hw, stationCutUnique c ?_⟩
  intro f hf
  rw [realFrame_pair_congr (Filter.EventuallyEq.rfl) (stationCutRepresentative c hw), h f hf]

end QG.Scalar.Measurements.Stations
