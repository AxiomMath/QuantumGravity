import QG.Scalar.Laboratory.Newton.Densities.NewtonPositionVolume
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition

/-! Pointwise position bounds for low-frequency physical waves. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow
open QG.Scalar.Records (rotorSpatialInverse rotorSpatialInverse_ae)
open private position_ball_sqrt from QG.Scalar.Laboratory.Newton.Densities.NewtonPositionVolume
open private weakHilbert weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taperedFourierMap taperedFourierMap_ae phaseVectorIso taperedPhase taperedPhase_norm
  norm_sq_L2 from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private taperedVector from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Position := Lp V 2 (volume : Measure Space3)

private theorem supported_wave_l1 (q : Position) {u : ℝ}
    (hs : ⇑q =ᵐ[volume] (Metric.ball (0 : Space3) u).indicator ⇑q) :
    Integrable ⇑q ∧ (∫ k, ‖q k‖) ≤ ‖q‖ * Real.sqrt (volume.real (Metric.ball (0 : Space3) u)) := by
  let D := Metric.ball (0 : Space3) u
  let I : Space3 → ℝ := D.indicator fun _ => 1
  let : IsFiniteMeasure ((volume : Measure Space3).restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hInt : IntegrableOn ⇑q D := ((Lp.memLp q).restrict D).integrable (by norm_num)
  have hI : MemLp I 2 volume :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet _ (.inr measure_ball_lt_top.ne)
  refine ⟨(hInt.integrable_indicator measurableSet_ball).congr hs.symm, ?_⟩
  have hprod : (fun k => ‖q k‖ * ‖I k‖) =ᵐ[volume] fun k => ‖q k‖ := by
    filter_upwards [hs] with k hk
    by_cases h : k ∈ D
    · simp [I, h]
    · have hz : q k = 0 := hk.trans (indicator_of_notMem h _)
      simp [hz]
  have hIeq : (fun k => ‖I k‖ ^ (2 : ℝ)) = I := by
    funext k
    by_cases hk : k ∈ D <;> simp [I, hk]
  have hMeasure : (∫ k, I k) = volume.real D := by
    simpa only [smul_eq_mul, mul_one] using
      (integral_indicator_const (μ := (volume : Measure Space3)) (s := D) (1 : ℝ) measurableSet_ball)
  have hH := integral_mul_norm_le_Lp_mul_Lq
    (by norm_num [Real.holderConjugate_iff] : (2 : ℝ).HolderConjugate 2)
    (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp q).norm)
    (by simpa only [ENNReal.ofReal_ofNat] using hI)
  simp only [norm_norm] at hH
  rw [integral_congr_ae hprod, hIeq, hMeasure,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  simpa only [Real.rpow_ofNat, ← norm_sq_L2 q, Real.sqrt_sq (norm_nonneg q)] using hH

/-- The Fourier volume of a ball gives a uniform position bound of order
`u * sqrt u` in the physical normalization. -/
theorem newton_position_low : ∃ C > (0 : ℝ), ∀ {u : ℝ}, 0 < u →
    ∀ {θ : Space3 → ℝ} (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1) {v : Amp},
      X 2 v → (∀ k : Space3, u ≤ ‖k‖ → v k = 0) →
      ∀ᵐ b ∂volume, ‖trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert (newtonPoint v)) b‖ ≤
        C * (u * Real.sqrt u) * normAmp v := by
  let a := (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹
  refine ⟨a * Real.sqrt (4 * Real.pi / 3), by dsimp only [a]; positivity, ?_⟩
  intro u hu θ hθ hθ₁ v hv hs
  let p := weakHilbert (newtonPoint v)
  let q := taperedFourierMap hθ hθ₁ p
  let D := Metric.ball (0 : Space3) u
  have hq : ⇑q =ᵐ[volume] taperedVector θ v := by
    simpa only [q, p, newton_point_eq hv] using taperedFourierMap_ae hθ hθ₁ hv
  have hqSupp : ⇑q =ᵐ[volume] D.indicator ⇑q := by
    filter_upwards [hq] with k hk
    by_cases hm : k ∈ D
    · exact (indicator_of_mem hm _).symm
    · have hz := hs k (le_of_not_gt fun hlt => hm (mem_ball_zero_iff.mpr hlt))
      rw [indicator_of_notMem hm, hk]
      ext i
      simp [taperedVector, hz]
  obtain ⟨hInt, hL1⟩ := supported_wave_l1 q hqSupp
  have hqNorm : ‖q‖ ≤ normAmp v := by
    change ‖phaseVectorIso (taperedPhase hθ hθ₁ p)‖ ≤ _
    rw [LinearIsometry.norm_map]
    refine (taperedPhase_norm hθ hθ₁ p).trans_eq ?_
    change ‖weakHilbert (newtonPoint v)‖ = normAmp v
    rw [newton_point_eq hv, ← weakNorm_physical hv]
    rfl
  have hRep : ⇑(rotorSpatialInverse V q) =ᵐ[volume] fun b =>
      a • ∫ k : Space3, cis ⟪k, b⟫_ℝ • q k := by
    simpa only [Lp.toLp_coeFn] using rotorSpatialInverse_ae hInt (Lp.memLp q)
  change ∀ᵐ b ∂volume, ‖rotorSpatialInverse V q b‖ ≤ _
  filter_upwards [hRep] with b hb
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [hb, norm_smul, Real.norm_of_nonneg ha]
  have hWave : ‖∫ k : Space3, cis ⟪k,b⟫_ℝ • q k‖ ≤ ∫ k : Space3, ‖q k‖ := by
    simpa only [norm_smul, norm_cis_delay, one_mul] using
      norm_integral_le_integral_norm (fun k : Space3 => cis ⟪k,b⟫_ℝ • q k)
  calc
    _ ≤ a * (‖q‖ * Real.sqrt (volume.real D)) := mul_le_mul_of_nonneg_left (hWave.trans hL1) ha
    _ ≤ a * (normAmp v * Real.sqrt (volume.real D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqNorm (Real.sqrt_nonneg _)) ha
    _ = _ := by rw [position_ball_sqrt _ hu.le]; ring

end QG.Scalar.Laboratory
