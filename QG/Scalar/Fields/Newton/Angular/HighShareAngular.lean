import QG.Scalar.Fields.Newton.Angular.HighAngularGradient
import QG.Scalar.Fields.Newton.Angular.HighAngularSplit
import QG.Scalar.Fields.Newton.Angular.HighHeightPrice
import QG.Scalar.Fields.Newton.Angular.HighShareFirst
import QG.Scalar.Integration.Propagation.RegisteredConeTolerance

/-! The angular remainder after signed strength normalization. -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (bandScale)
open QG.Scalar.Integration.RegisteredContinuation (coneJetPrice coneJetPrice_pos)
open private weakNorm weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedDamping from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private NewtonFirstLimit.of_pair from QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit
open private reciprocal_price_of_clock from QG.Scalar.Fields.Newton.Angular.HighHeightPrice

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

private theorem share_cone_price {j : ℕ} (hj : 1 ≤ (j : ℝ)) (N : ℕ) :
    coneJetPrice j * ((1 + (N : ℝ))^(2*j))⁻¹ ≤ Real.exp (-(j : ℝ)) := calc
  _ ≤ coneJetPrice j := mul_le_of_le_one_right (coneJetPrice_pos j).le
    (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg N))))
  _ ≤ Real.exp (-(j : ℝ)^2) := by
    unfold coneJetPrice
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  _ ≤ Real.exp (-(j : ℝ)) := Real.exp_le_exp.mpr (by
    nlinarith only [mul_nonneg (show 0 ≤ (j : ℝ) by positivity) (sub_nonneg.mpr hj)])

private theorem share_angular_factor_limit (c : Constants) {j : ℕ → ℕ}
    (hj : Tendsto j atTop atTop) :
    Tendsto (fun n => highAngularFactor c (j n)) atTop (𝓝 (c.mass⁻¹ ^ 2)) := by
  have hjR : Tendsto (fun n => (j n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj
  have hBand : Tendsto (fun n => bandScale (j n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0 < (3 / 4 : ℝ))).comp hjR)
  have hDamp : Tendsto (fun n => trialOrderedDamping (j n)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (500 : ℕ) ≠ 0)).comp hBand)
  have hExp : Tendsto (fun n => Real.exp (-(j n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hjR)
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hDamp
  have h₂ := (tendsto_const_nhds (x := (1 : ℝ))).sub (hExp.const_mul 3)
  simpa only [highAngularFactor, mul_zero, sub_zero, mul_one] using
    (h₁.const_mul (c.mass⁻¹ ^ 2)).mul h₂

/-- The cone price absorbs the reciprocal signed strength in the value.
The rescaled derivative has the original weak angular-gradient price. -/
theorem high_share_angular_zero (c : Constants) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {ρ s : ℕ → ℝ} (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (ht : Tendsto ρ atTop (𝓝 0))
    {σ K : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hScale : Tendsto (fun n => s n * (ρ n)^2) atTop (𝓝 σ))
    (hCap : ∀ᶠ n in atTop, s n ≤ K * (j n : ℝ)^2)
    {v : ℕ → E} {x : E} (hv : Tendsto v atTop (𝓝 x))
    {g : ℕ → E → ℝ} (hg : ∀ᶠ n in atTop, NewtonKernelPair (g n) ∧
      ContDiff ℝ ∞ (newtonGradient (g n)) ∧ ∃ N : ℕ,
      ∀ y, weakNorm y ≤ 1 → ∀ k ≤ 3, ∀ z : Fin k → E, (∀ l, weakNorm (z l) ≤ 1) →
        |iteratedFDeriv ℝ k (g n) y z| ≤ coneJetPrice (j n) * ((1 + (N : ℝ))^(2*j n))⁻¹) :
    NewtonFirstLimit v (fun n y => (ρ n)⁻¹ * (highAngularFactor c (j n) * g n (ρ n • y))) 0 0 := by
  let A := Real.sqrt (σ / 2 / K)
  let C := A⁻¹
  let e (n : ℕ) := Real.exp (-(j n : ℝ))
  have hA : 0 < A := Real.sqrt_pos.mpr (div_pos (half_pos hσ) hK)
  have hjR : Tendsto (fun n => (j n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj
  have hj₁ := hjR.eventually_ge_atTop 1
  have hInv : ∀ᶠ n in atTop, |(ρ n)⁻¹| ≤ C * (j n : ℝ) := by
    filter_upwards [hρ, hCap, hj₁, hScale.eventually (eventually_gt_nhds (half_lt_self hσ))]
      with n hn hCapₙ hjₙ hClock
    have hj₀ : 0 < (j n : ℝ) := zero_lt_one.trans_le hjₙ
    have hLower : A * (j n : ℝ)⁻¹ ≤ |ρ n| :=
      reciprocal_price_of_clock (half_pos hσ) hK hj₀ (abs_pos.mpr hn)
        (by simpa only [sq_abs] using hClock.le) hCapₙ
    simpa only [C, abs_inv, mul_inv, inv_inv] using
      inv_anti₀ (mul_pos hA (inv_pos.mpr hj₀)) hLower
  have hDecay : Tendsto e atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hjR)
  have hFast : Tendsto (fun n => C * ((j n : ℝ) * e n)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
    simpa only [e, Function.comp_apply, Real.rpow_one, neg_one_mul, mul_zero] using
      (h.comp hjR).const_mul C
  have hScaled : Tendsto (fun n => ρ n • v n) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using ht.smul hv
  have hWeak : Tendsto (fun n => weakNorm (ρ n • v n)) atTop (𝓝 0) := by
    simpa only [weakNorm, Function.comp_apply, map_zero, norm_zero] using
      (((weakHilbert.continuous.tendsto (0 : E)).comp hScaled).norm)
  let f (n : ℕ) (y : E) := (ρ n)⁻¹ * g n (ρ n • y)
  let G (n : ℕ) := newtonGradient (g n) (ρ n • v n)
  have hLate : ∀ᶠ n in atTop, |g n (ρ n • v n)| ≤ e n ∧ weakNorm (G n) ≤ e n ∧
      HasFDerivAt (f n) (trialWeakPhasePair (G n)) (v n) := by
    filter_upwards [hg, hWeak.eventually_le_const zero_lt_one, hρ, hj₁] with n hJet hUnit hn hjₙ
    obtain ⟨hp, hG, N, hTests⟩ := hJet
    have hTest := hTests (ρ n • v n) hUnit
    have hPrice := share_cone_price hjₙ N
    have hValue : |g n (ρ n • v n)| ≤ coneJetPrice (j n) * ((1 + (N : ℝ))^(2*j n))⁻¹ := by
      simpa only [iteratedFDeriv_zero_apply] using hTest 0 (by decide) Fin.elim0 (fun l => Fin.elim0 l)
    have hGradient := high_angular_gradient_weak hp hG (ρ n • v n)
      (mul_nonneg (coneJetPrice_pos _).le (by positivity)) hTest
    refine ⟨hValue.trans hPrice, hGradient.1.trans hPrice, ?_⟩
    simpa only [f, G, zero_add, pow_one, pow_zero, inv_one, one_smul] using
      high_share_scale (u := v n) hn 0 (hp (ρ n • v n))
  have hValue : Tendsto (fun n => f n (v n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hFast
    filter_upwards [hLate, hInv] with n hBound hInvₙ
    change ‖(ρ n)⁻¹ * g n (ρ n • v n)‖ ≤ C * ((j n : ℝ) * e n)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul hInvₙ hBound.1 (abs_nonneg _) (by positivity)
  have hGradient : Tendsto (fun n => weakHilbert (G n)) atTop (𝓝 (weakHilbert 0)) := by
    rw [map_zero]
    exact squeeze_zero_norm' (hLate.mono fun _ h => h.2.1) hDecay
  have hFirst : NewtonFirstLimit v f 0 0 :=
    NewtonFirstLimit.of_pair hValue hGradient (hLate.mono fun _ h => h.2.2)
  have hResult := high_share_factor hFirst (share_angular_factor_limit c hj)
  rw [mul_zero, smul_zero] at hResult
  apply high_share_congr hResult
  exact .of_forall fun n => .of_forall fun y => by
    dsimp only [f]
    ring

end QG.Scalar.Fields
