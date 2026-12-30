import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorGradient
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedStage

/-! The Taylor tail on the strong ball and its cost on a lower-edge band. -/

noncomputable section

open Filter
open scoped ENNReal NNReal

namespace QG.Scalar.Fields

open ScalarModel Scattering
open Canonical.CellRegion (bandScale)
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private trialTaylorCoeff_eq from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorBounds

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- The literal inclusive cutoff has a quadratic geometric tail on one strong ball. -/
theorem high_cone_taylor (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (N : ℕ) (z : ↥freeSpace), 1 ≤ N → ‖z‖ ≤ r →
      |trialTaylorCutoff (trialEinsteinPhysicalRemainder c) N z -
        trialEinsteinPhysicalRemainder c z| ≤ C * (1/2:ℝ)^N * ‖z‖^2 := by
  let f := trialEinsteinPhysicalRemainder c
  obtain ⟨p, R, hR⟩ := trialEinsteinPhysicalRemainder_analytic c
  obtain ⟨r, hr₀, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR.r_pos
  have hr' : 0 < r := by exact_mod_cast hr₀
  have hr : 0 < (r : ℝ) := by exact_mod_cast hr'
  obtain ⟨C, hC, hCoeff⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr' (hrR.trans_le hR.r_le)
  refine ⟨(r:ℝ)/2, 4*C/(r:ℝ)^2, half_pos hr, by positivity, ?_⟩
  intro N z hN hz
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let t := ‖z‖ / (r:ℝ)
  have ht₀ : 0 ≤ t := div_nonneg (norm_nonneg _) hr.le
  have ht : t ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith only [hz])
  have hzNN : ‖z‖₊ < r := by
    exact_mod_cast (show ‖z‖ < (r:ℝ) by linarith only [hz, hr])
  have hBall : z ∈ Metric.eball (0 : ↥freeSpace) R := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact (ENNReal.coe_lt_coe.2 hzNN).trans hrR
  have hSeries : HasSum (fun n : ℕ => p n (fun _ => z)) (f z) := by
    simpa only [zero_add] using hR.hasSum hBall
  have hCut : trialTaylorCutoff f (N+1) z =
      ∑ n ∈ Finset.range (N+1+1), p n (fun _ => z) := by
    simp only [trialTaylorCutoff, trialTaylorCoeff_eq hR, f]
  have hTail : HasSum (fun m : ℕ => p (m+(N+1+1)) (fun _ => z))
      (f z - trialTaylorCutoff f (N+1) z) := by
    rw [hCut]
    exact (hasSum_nat_add_iff' (N+1+1)).2 hSeries
  let A := C*t^2*(1/2:ℝ)^N
  have hGeo : HasSum (fun m : ℕ => A*(1/2:ℝ)^m) (A*2) :=
    hasSum_geometric_two.mul_left A
  have hTerm (n : ℕ) : ‖p n (fun _ => z)‖ ≤ C*t^n := calc
    _ ≤ ‖p n‖ * ‖z‖^n := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (p n).le_opNorm (fun _ => z)
    _ ≤ (C / (r:ℝ)^n) * ‖z‖^n :=
      mul_le_mul_of_nonneg_right (hCoeff n) (pow_nonneg (norm_nonneg _) n)
    _ = _ := by dsimp only [t]; rw [div_pow]; ring
  have hMajorant (m : ℕ) : ‖p (m+(N+1+1)) (fun _ => z)‖ ≤ A*(1/2:ℝ)^m := calc
    _ ≤ C*t^(m+(N+1+1)) := hTerm _
    _ = (C*t^2)*t^(N+m) := by
      rw [show m+(N+1+1) = 2+(N+m) by omega, pow_add]
      ring
    _ ≤ (C*t^2)*(1/2:ℝ)^(N+m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ ht _) (by positivity)
    _ = _ := by rw [pow_add]; dsimp only [A]; ring
  change |trialTaylorCutoff f (N+1) z - f z| ≤ (4*C/(r:ℝ)^2)*(1/2:ℝ)^(N+1)*‖z‖^2
  calc
    _ = ‖f z - trialTaylorCutoff f (N+1) z‖ := by rw [Real.norm_eq_abs, abs_sub_comm]
    _ ≤ A*2 := hTail.norm_le_of_bounded hGeo hMajorant
    _ = _ := by dsimp only [A, t]; rw [div_pow, pow_succ]; ring

/-- The support multiplier is squared before being charged to the stage bias. -/
private theorem high_cone_taylor_budget (c : Constants) {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop,
      C * (1/2:ℝ)^(j^4) * (1+4*(bandScale j)^32/c.length^2)^2 ≤
        trialOrderedStageBeta a j / 8 := by
  let K := 1+4/c.length^2
  let D := C*K^2
  let k := Real.sqrt a / 8
  let q := Real.log 2
  have hD : 0 ≤ D := mul_nonneg hC.le (sq_nonneg _)
  have hk : 0 < k := by dsimp only [k]; positivity
  have hq : 0 < q := Real.log_pos (by norm_num)
  have hCast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), hCast.eventually_ge_atTop (66/q),
    (Real.tendsto_exp_atTop.comp hCast).eventually_ge_atTop (D/k)] with j hj hSize hPrice
  let B := 1+4*(bandScale j)^32/c.length^2
  have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj₁ : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hRpow : (j : ℝ)^(3/4:ℝ) ≤ j :=
    (Real.rpow_le_rpow_of_exponent_le hj₁ (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hLinear : 66*(j:ℝ) ≤ q*(j:ℝ)^4 := calc
    _ ≤ ((j:ℝ)*q)*j := mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp hSize) hj₀
    _ = q*(j:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj₁ (by decide : (2:ℕ) ≤ 4)) hq.le
  have hHalf : (1/2:ℝ)^(j^4) = Real.exp (-(q*(j:ℝ)^4)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : 0 < (1/2:ℝ)),
      one_div, Real.log_inv, Nat.cast_pow]
    exact congrArg Real.exp (neg_mul q ((j:ℝ)^4))
  have hBand : 1 ≤ bandScale j := Real.one_le_exp (Real.rpow_nonneg hj₀ _)
  have hB : B ≤ K*(bandScale j)^32 := by
    dsimp only [B, K]
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    exact add_le_add (one_le_pow₀ hBand) le_rfl
  have hBandExp : (bandScale j)^64 = Real.exp (64*(j:ℝ)^(3/4:ℝ)) := by
    norm_num only [bandScale, ← Real.exp_nat_mul, Nat.cast_ofNat]
  have hGain : D * Real.exp (-(j:ℝ)) ≤ k := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr
      (by simpa only [Function.comp_apply, mul_comm (Real.exp (j:ℝ)) k] using (div_le_iff₀ hk).mp hPrice)
  change C*(1/2:ℝ)^(j^4)*B^2 ≤ _
  calc
    _ ≤ C*(1/2:ℝ)^(j^4)*(K*(bandScale j)^32)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp only [B]; positivity) hB 2)
        (by positivity)
    _ = D * Real.exp (64*(j:ℝ)^(3/4:ℝ)-q*(j:ℝ)^4) := by
      dsimp only [D]
      rw [hHalf, mul_pow, ← pow_mul, show (32:ℕ)*2 = 64 by decide, hBandExp,
        sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ D * Real.exp (-(j:ℝ)-(j:ℝ)/2) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hLinear, hRpow, hj₀])) hD
    _ = (D * Real.exp (-(j:ℝ))) * Real.exp (-(j:ℝ)/2) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_div]
      dsimp only [D]
      ring
    _ ≤ k * Real.exp (-(j:ℝ)/2) := mul_le_mul_of_nonneg_right hGain (Real.exp_pos _).le
    _ = _ := by dsimp only [k, trialOrderedStageBeta]; ring

/-- On the strong ball, degree `j^4` pays one eighth of the stage bias
when the strong norm is bounded by the lower-edge support multiplier. -/
theorem high_cone_taylor_stage (c : Constants) :
    ∃ r : ℝ, 0 < r ∧ ∀ a > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ (z : ↥freeSpace) {u : ℝ}, 0 ≤ u → ‖z‖ ≤ r →
        ‖z‖ ≤ (1+4*(bandScale j)^32/c.length^2)*u →
        |trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (j^4) z -
          trialEinsteinPhysicalRemainder c z| ≤ trialOrderedStageBeta a j / 8 * u^2 := by
  obtain ⟨r, C, hr, hC, hTail⟩ := high_cone_taylor c
  refine ⟨r, hr, ?_⟩
  intro a ha
  filter_upwards [eventually_ge_atTop (1:ℕ), high_cone_taylor_budget c hC ha] with j hj hBudget
  intro z u hu hz hBand
  let B := 1+4*(bandScale j)^32/c.length^2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  calc
    _ ≤ C*(1/2:ℝ)^(j^4)*‖z‖^2 := hTail _ z (one_le_pow₀ hj) hz
    _ ≤ C*(1/2:ℝ)^(j^4)*(B*u)^2 :=
      mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB hu)).mpr hBand) (by positivity)
    _ = (C*(1/2:ℝ)^(j^4)*B^2)*u^2 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBudget (sq_nonneg _)

end QG.Scalar.Fields
