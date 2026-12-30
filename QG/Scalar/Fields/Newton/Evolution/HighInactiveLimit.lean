import QG.Scalar.Fields.Newton.Activation.NewtonStrictCone
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasured
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareRate
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

/-! A high angular miss has zero leading amplitude. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order ae_of_ampLp_eq xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newton_energy_label)
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private angularDensityIntegrand_integrable from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasured
open private sqAmp_integrable from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
open private endpoint_flux_smul endpoint_energy_charge_tendsto
  from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The angular miss forces the energy-normalized leading label to the
boundary of the free cone, where an amplitude can only vanish. -/
theorem high_inactive_limit {c : Constants} {W : Windows} {δ a : ℝ} {L b : ℕ → ℝ}
    {x : ℕ → Amp} {u : Amp} (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a)
    (hx : BroadEntry c L b x) (hu : Amplitude u)
    (hW : ∀ m, Amplitude (weightAmp (labelWeight m) u))
    (hFirst : MiddleInput (fun n => broadShareCost W δ a L b n * (b n)^2)
      (fun n => x n - b n • u))
    (hGap : ∀ᶠ n in atTop,
      let y := toEnergy c (x n)
      let d := L n * xNorm 0 y ^ 2
      L n ^ (99/100 : ℝ) / 4 ≤ d ∧ d - ‖L n • flux y‖ ≤ L n ^ (95/100 : ℝ)) :
    u =ᵐ[volume] 0 := by
  let y (n : ℕ) := toEnergy c (x n)
  let Y := toEnergy c u
  let z (n : ℕ) := (b n)⁻¹ • y n
  let r (n : ℕ) := x n - b n • u
  let C := broadShareCost W δ a L b
  let E (v : Amp) := normAmp v ^ 2
  have hY : Amplitude Y :=
    (amplitude_norm_of_order (newton_energy_label c 0 hu (hW 1)).1).1
  have hy (n : ℕ) : Amplitude (y n) :=
    (amplitude_norm_of_order (newton_energy_label c 0 (hx.input.valid n)
      (hx.input.weighted n 1)).1).1
  have hz (n : ℕ) : Amplitude (z n) := line_valid (hy n) _
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  have hr (n : ℕ) : toEnergy c (r n) = y n - b n • Y := by
    funext k
    simp only [r, y, Y, toEnergy, weightedAmp, Pi.sub_apply, Pi.smul_apply, smul_sub]
    rw [smul_comm (Real.sqrt (c.hbar * ‖k‖)) (b n)]
  obtain ⟨K, hK, hSize⟩ := hFirst.size 1
  have hClose : Tendsto (fun n => normAmp (z n - Y)) atTop (𝓝 0) := by
    have hDecay := (broad_share_rate (W := W) hδ ha hs).const_mul (Real.sqrt c.hbar * K)
    apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) _
      (by simpa only [mul_zero] using hDecay)
    filter_upwards [hb, hSize] with n hbn hSize
    have hR := newton_energy_label c 0 (hFirst.valid n) (hFirst.weighted n 1)
    have hAmp := (amplitude_norm_of_order hR.1).1
    have hBound : normAmp (toEnergy c (r n)) ≤
        Real.sqrt c.hbar * (K * (C n * (b n)^2)) := by
      rw [← xNorm_zero_eq_normAmp]
      exact hR.2.trans (mul_le_mul_of_nonneg_left hSize (Real.sqrt_nonneg _))
    have hDiff : z n - Y = (b n)⁻¹ • toEnergy c (r n) := by
      rw [hr, smul_sub, inv_smul_smul₀ hbn]
    have hC : 1 ≤ C n := broad_share_cost W δ a L b n
    have hSquare : C n ≤ C n ^ 2 := by
      nlinarith only [mul_nonneg (zero_le_one.trans hC) (sub_nonneg.mpr hC)]
    calc
      _ = |(b n)⁻¹| * normAmp (toEnergy c (r n)) := by
        rw [hDiff]
        exact normAmp_real_smul (b n)⁻¹ (f := toEnergy c (r n)) hAmp
      _ ≤ |(b n)⁻¹| * (Real.sqrt c.hbar * (K * (C n * (b n)^2))) :=
        mul_le_mul_of_nonneg_left hBound (abs_nonneg _)
      _ = (Real.sqrt c.hbar * K) * (C n * |b n|) := by
        rw [abs_inv, ← sq_abs (b n)]
        field_simp [abs_ne_zero.mpr hbn]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hSquare (abs_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) hK)
  have hCharge := endpoint_energy_charge_tendsto hz hY hClose
  have hEnergy : Tendsto (fun n => E (z n)) atTop (𝓝 (E Y)) :=
    (continuous_fst.tendsto _).comp hCharge
  have hFlux : Tendsto (fun n => flux (z n)) atTop (𝓝 (flux Y)) :=
    (continuous_snd.tendsto _).comp hCharge
  have hRelative : ∀ᶠ n in atTop,
      E (z n) - ‖flux (z n)‖ ≤ (4 * L n ^ (-4/100 : ℝ)) * E (z n) := by
    filter_upwards [hs.1.eventually_gt_atTop 0, hb, hGap] with n hLn hbn hGap
    have hScale : y n = b n • z n := (smul_inv_smul₀ hbn _).symm
    have hPos : 0 < L n * (b n)^2 := mul_pos hLn (sq_pos_of_ne_zero hbn)
    have hTime : L n * xNorm 0 (y n) ^ 2 = (L n * (b n)^2) * E (z n) := by
      rw [xNorm_zero_eq_normAmp, hScale, normAmp_real_smul _ (hz n), mul_pow, sq_abs]
      unfold E
      ring
    have hSpace : ‖L n • flux (y n)‖ = (L n * (b n)^2) * ‖flux (z n)‖ := by
      rw [hScale, endpoint_flux_smul, smul_smul, norm_smul, Real.norm_of_nonneg hPos.le]
    have hBound : L n * xNorm 0 (y n) ^ 2 - ‖L n • flux (y n)‖ ≤
        (4 * L n ^ (-4/100 : ℝ)) * (L n * xNorm 0 (y n) ^ 2) := calc
      _ ≤ L n ^ (95/100 : ℝ) := hGap.2
      _ = L n ^ (-4/100 : ℝ) * L n ^ (99/100 : ℝ) := by
        rw [← Real.rpow_add hLn]
        norm_num
      _ = (4 * L n ^ (-4/100 : ℝ)) * (L n ^ (99/100 : ℝ) / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGap.1 (by positivity)
    rw [hTime, hSpace] at hBound
    apply le_of_mul_le_mul_left _ hPos
    convert hBound using 1 <;> ring
  have hDecay : Tendsto (fun n => 4 * L n ^ (-4/100 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 4/100)).comp hs.1).const_mul 4
  have hUpper : Tendsto (fun n => (4 * L n ^ (-4/100 : ℝ)) * E (z n)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hDecay.mul hEnergy
  have hBoundary : E Y ≤ ‖flux Y‖ :=
    sub_nonpos.mp (le_of_tendsto_of_tendsto (hEnergy.sub hFlux.norm) hUpper hRelative)
  have hNorm : normAmp Y = 0 := by
    by_contra hne
    have hp : 0 < normAmp Y := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
    have hCoord (i : Fin 3) : flux Y i = ∫ k : Space3, unitDirection k i * ScalarModel.sq Y k := by
      let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
      change proj (∫ k, (ScalarModel.sq Y k / ‖k‖) • k) = _
      rw [← proj.integral_comp_comm (angularDensityIntegrand_integrable (sqAmp_integrable hY))]
      apply integral_congr_ae
      exact .of_forall fun k => by
        change (ScalarModel.sq Y k / ‖k‖) * k i = (‖k‖⁻¹ * k i) * ScalarModel.sq Y k
        rw [div_eq_mul_inv]
        ring
    have hFluxNorm : ‖flux Y‖ ^ 2 = flux Y 0 ^ 2 + flux Y 1 ^ 2 + flux Y 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hStrict := newton_strict_cone hY hp
    dsimp only at hStrict
    rw [← hCoord 0, ← hCoord 1, ← hCoord 2, ← hFluxNorm] at hStrict
    exact (not_lt_of_ge (pow_le_pow_left₀ (sq_nonneg (normAmp Y)) hBoundary 2)) hStrict
  have hLpZero : ampLp Y = 0 := norm_eq_zero.mp ((ampLp_norm hY).trans hNorm)
  have hAe : Y =ᵐ[volume] (0 : Amp) :=
    ae_of_ampLp_eq hY zero_amplitude (hLpZero.trans ampLp_zero.symm)
  filter_upwards [toAmp_toEnergy c u, hAe] with k hk hYk
  rw [← hk]
  change toAmp c Y k = 0
  simp [toAmp, weightedAmp, hYk]

end QG.Scalar.Fields
