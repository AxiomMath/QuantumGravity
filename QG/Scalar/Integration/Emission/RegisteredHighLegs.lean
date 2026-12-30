import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeShell

/-! Volume V · Emission placement. A single leg of the high residual cannot pay a fixed
fraction of its total ordinary energy. The filling lower bound is uniform over every
permitted mass above the threshold. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.BodyPlacement
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget price_kappa_pos priceChart_ratio_limits)
open QG.Scalar.Binding.HardLarge (frequency_nonneg nearestScale_one_le priceTarget_eq marker_le_two bandSum_eq_sum_legs)
open private level_one_le radius_one_le radius_le_level width_le_of_level
  from QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeShell

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {b : Radius} {s : IdleLaw.Setting}
    {p : Body.Calibration b} {e M τ C ε : ℝ} {n : ℕ} {k : Shell n} {σ : Spins n}

private theorem price_margin (p : Body.Calibration b) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, 6 * M ^ (10 / 9 : ℝ) < ε * (priceTarget p true M - 1) := by
  let K := (Body.kappa p true) ^ (-8 / 3 : ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos (price_kappa_pos p true) _
  let d := ε * (1 / 2) * K
  have hd : 0 < d := by unfold d; positivity
  have hRatio : Tendsto (fun m => m / nearestScale m) atTop (𝓝 1) := by
    have h := (priceChart_ratio_limits p false).2.1
    have hκ : Body.kappa p false = p.κ := by simp [Body.kappa]
    simpa [QG.Scalar.Binding.PressureFillingPriceChart.priceChart, hκ, p.price.1.ne'] using h
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hRatio.eventually_const_lt (show (1 : ℝ)/2 < 1 by norm_num),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/9)).eventually_gt_atTop ((6+ε)/d)]
    with M hM hfrac hdy
  have hpos := zero_lt_one.trans_le hM
  have hscale := Real.one_le_rpow hM (show (0:ℝ) ≤ 10/9 by norm_num)
  have hcost : 6 + ε < d * M ^ (5 / 9 : ℝ) := (div_lt_iff₀' hd).mp hdy
  have hgap := mul_lt_mul_of_pos_right hcost (zero_lt_one.trans_le hscale)
  rw [mul_assoc d, ← Real.rpow_add hpos, show (5/9:ℝ) + 10/9 = 5/3 by norm_num] at hgap
  have hprice : d * M ^ (5 / 3 : ℝ) ≤ ε * priceTarget p true M := by
    rw [priceTarget_eq p hM, ← mul_assoc ε, ← mul_assoc ε]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac.le hε.le) hK.le)
      (Real.rpow_nonneg hpos.le _)
  linarith only [hgap, hprice, mul_le_mul_of_nonneg_left hscale hε.le]

private theorem high_filling_le (hs : threshold s < M) (hC : C ≤ r s.1 ^ (1/10:ℝ))
    (hτ : τ ≤ 1 / 2048) (h : EmissionRest.High c p s e M τ C k σ) :
    priceTarget p true M - 1 ≤ Body.energy c k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ := h
  have hem := width_le_of_level (K := 1) hs zero_le_one (by simpa using hC)
    (by linarith : -1 + 2 * τ ≤ -(1 / 9 : ℝ))
  have hsum : Body.bandSum c k (Body.filling (nearestScale M)) ≤ Body.energy c k := by
    rw [bandSum_eq_sum_legs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => frequency_nonneg c (k i))
  have hneg := (neg_le_abs _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hf)
  unfold priceTarget
  linarith only [hneg, hem, hsum]

private theorem high_leg_le (hs : threshold s < M) (hC : C ≤ r s.1 ^ (1/10:ℝ))
    (h : EmissionRest.High c p s e M τ C k σ) (i : Fin n) :
    frequency c (k i) ≤ 6 * M ^ (10 / 9 : ℝ) := by
  let a := nearestScale M
  let F := bandLegs c k (Body.filling a)
  let J := bandLegs c k (markerBand a)
  let H := bandLegs c k (Body.hardBand M)
  let P := bandLegs c k (partnerBand s C)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htravel, _⟩ := h
  change (∑ j ∈ (F ∪ J ∪ H ∪ P)ᶜ, frequency c (k j)) ≤ 6 * r s.1 at htravel
  have hR := radius_one_le s
  have hM := level_one_le hs
  have ha := nearestScale_one_le hM
  have hMR := radius_le_level hs
  have hM' : M ≤ M ^ (10 / 9 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hM (show (1 : ℝ) ≤ 10 / 9 by norm_num)
  by_cases hi : i ∈ F ∪ J ∪ H ∪ P
  · simp only [Finset.mem_union] at hi
    rcases hi with ((hf | hj) | hh) | hp
    · have hz := (Finset.mem_filter.mp hf).2.2.trans
        (Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num))
      linarith only [hz, hM, hM']
    · have hz := marker_le_two ha (Finset.mem_filter.mp hj).2
      linarith only [hz, hM, hM']
    · have hz : frequency c (k i) < M / 3 := (Finset.mem_filter.mp hh).2.2
      linarith only [hz, hM, hM']
    · have hr := zero_lt_one.trans_le hR
      have hz : frequency c (k i) ≤ r s.1 := calc
        _ ≤ C * r s.1 ^ (2 / 5 : ℝ) := (Finset.mem_filter.mp hp).2.2
        _ ≤ r s.1 ^ (1/10:ℝ) * r s.1 ^ (2/5:ℝ) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le _)
        _ ≤ r s.1 := by
          rw [← Real.rpow_add hr]
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR
            (show (1/10:ℝ) + 2/5 ≤ 1 by norm_num)
      linarith only [hz, hMR, hR]
  · have hz := (Finset.single_le_sum (f := fun j => frequency c (k j))
      (fun j _ => frequency_nonneg c (k j)) (Finset.mem_compl.mpr hi)).trans htravel
    linarith only [hz, hMR]

/-- The same floor handles arbitrary sectors, travelling multiplicities,
partner wave, and actual nearest-scale rounding. -/
theorem eventually_high_legs (p : Body.Calibration b) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ {c : Constants} {s : IdleLaw.Setting} {e τ C : ℝ}
      {n : ℕ} {k : Shell n} {σ : Spins n}, threshold s < M →
      C ≤ r s.1 ^ (1 / 10 : ℝ) → τ ≤ 1 / 2048 →
      EmissionRest.High c p s e M τ C k σ →
      6 * r s.1 < ε * Body.energy c k ∧ ∀ i, frequency c (k i) < ε * Body.energy c k := by
  filter_upwards [price_margin p hε] with M hM
  intro c s e τ C n k σ hs hC hτ h
  have hgap := hM.trans_le (mul_le_mul_of_nonneg_left (high_filling_le hs hC hτ h) hε.le)
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left (radius_le_level hs) (by norm_num)) hgap,
    fun i => (high_leg_le hs hC h i).trans_lt hgap⟩

end QG.Scalar.Integration.RegisteredEmission
