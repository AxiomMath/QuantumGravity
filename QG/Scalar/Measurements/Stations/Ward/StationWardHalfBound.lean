import QG.Scalar.Measurements.Stations.Ward.StationWardHalfIntegral
import QG.Scalar.Measurements.Stations.Ward.StationWardSplit

/-! Interpolating integer graph estimates and comparing with the physical energy weight. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

open private ampDensity normAmp_eq_integral_density weighted_amp_of_bound ampDensity_weighted
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

private theorem stationWardFractionNorm {f : Amp} (hf : Amplitude f) {t : ℝ} (ht : 0 < t) :
    let w := fun p : Space3 => (1+‖p‖)/(1+‖p‖+t)
    (∫ p : Space3, (w p)^2 * ‖ampLp f p‖^2) = normAmp (weightedAmp f w)^2 := by
  intro w
  have hw : Measurable w := by unfold w; fun_prop
  have bound (p : Space3) : |w p| ≤ 1 := by
    have hp : 0 < 1+‖p‖ := by positivity
    rw [abs_of_nonneg (div_nonneg hp.le (add_pos hp ht).le)]
    exact (div_le_one (add_pos hp ht)).mpr (le_add_of_nonneg_right ht.le)
  have nonneg : 0 ≤ ∫ p, ampDensity (weightedAmp f w) p :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [normAmp_eq_integral_density (weighted_amp_of_bound hf hw zero_le_one bound),
    Real.sq_sqrt nonneg]
  apply integral_congr_ae
  filter_upwards [frameRep_ampLp hf] with p hp
  rw [ampDensity_weighted,sq_abs,PiLp.norm_sq_eq_of_L2]
  exact congrArg (fun z : Fibre => (w p)^2 * ∑ i, ‖z i‖^2) hp

theorem stationWardHalfBound {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hF : StationWardDomain (ampLp f)) (hG : StationWardDomain (ampLp g))
    {M : ℝ} (hM : 0 < M)
    (bound : ∀ t > (0:ℝ), let w := fun p : Space3 => (1+‖p‖)/(1+‖p‖+t)
      normAmp (weightedAmp g w) ≤ M * normAmp (weightedAmp f w)) :
    ‖stationWardUp (ampLp g)‖ ≤ M * ‖stationWardUp (ampLp f)‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg M),← stationWardHalfIntegral hG,
    ← stationWardHalfIntegral hF,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have pos : 0 < t := ht
  rw [stationWardFractionNorm hg pos,stationWardFractionNorm hf pos,
    ← ENNReal.ofReal_mul (sq_nonneg M),← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) (bound t pos) 2)

theorem stationWardUpEnergy (c : Constants) {f : Amp} (hf : Annular f)
    (hF : StationWardDomain (ampLp f)) :
    ‖stationWardUp (ampLp f)‖ ≤ (1+(Real.sqrt c.hbar)⁻¹) *
      (normAmp f + normAmp (toEnergy c f)) := by
  let a := (Real.sqrt c.hbar)⁻¹
  have ha := Real.sqrt_pos.mpr c.quantum
  have ha₀ : 0 ≤ a := (inv_pos.mpr ha).le
  have he := (stationAnnularEnergy c hf).1
  have rep : ∀ᵐ p ∂(volume : Measure Space3), ampLp (toEnergy c f) p =
      Real.sqrt (c.hbar * ‖p‖) • ampLp f p := by
    filter_upwards [frameRep_ampLp he,frameRep_ampLp hf.1] with p hp hq
    apply PiLp.ext
    intro i
    exact congrFun (hp.trans (congrArg (Real.sqrt (c.hbar * ‖p‖) • ·) hq.symm)) i
  calc
    _ ≤ ‖ampLp f + a • ampLp (toEnergy c f)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [stationWardUp_apply hF,rep,Lp.coeFn_add (ampLp f) (a • ampLp (toEnergy c f)),
        Lp.coeFn_smul a (ampLp (toEnergy c f))] with p h h' h₁ h₂
      have eq : a * Real.sqrt (c.hbar * ‖p‖) = Real.sqrt ‖p‖ := by
        rw [Real.sqrt_mul c.quantum.le,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
      have sum : ampLp f p + Real.sqrt ‖p‖ • ampLp f p =
          (1+Real.sqrt ‖p‖) • ampLp f p := by rw [add_smul,one_smul]
      rw [h,h₁,Pi.add_apply,h₂,Pi.smul_apply,h',smul_smul,eq,sum,
        norm_smul_of_nonneg (Real.sqrt_nonneg _),norm_smul_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.sqrt_le_iff.mpr ⟨by positivity,by
        nlinarith only [Real.sq_sqrt (norm_nonneg p),Real.sqrt_nonneg ‖p‖]⟩
    _ ≤ ‖ampLp f‖ + ‖a • ampLp (toEnergy c f)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul_of_nonneg ha₀,ampLp_norm he,ampLp_norm hf.1]
      change _ ≤ (1+a) * _
      nlinarith only [show 0 ≤ normAmp (toEnergy c f) from Real.sqrt_nonneg _,
        mul_nonneg ha₀ (show 0 ≤ normAmp f from Real.sqrt_nonneg _)]

end QG.Scalar.Measurements.Stations
