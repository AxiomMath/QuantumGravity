import QG.Scalar.Fields.Newton.Evolution.HighNearScale
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedConeSum
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedStageBudgets

/-! The finite Planck margin at the same moving stages as the near list. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open Canonical.CellRegion (scale)
open Canonical.RadialDelay (Windows)
open Scattering (TrialOnsets trialOrderedStageGamma trialOrderedMarginFloor)
open private stageGamma_eq_exp from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedStageBudgets

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The previous completed onset interval already pays an arbitrary
multiple of the current stage in logarithmic radius. -/
private theorem high_planck_stage_log {W : Windows} (hW : TrialOnsets W) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ i, HighNearScale W L i →
      B * (W.stage (scale i) : ℝ) ≤ Real.log L := by
  obtain ⟨d, hFour, hGrow, hAt⟩ := hW.levels
  let R (k : ℕ) := (2:ℝ)^d k
  have hR (k : ℕ) : 1 < R k := (by norm_num : (1:ℝ) < 4).trans_le (hFour k)
  have hNext (k : ℕ) : R k < R (k+1) :=
    (lt_self_pow₀ (hR k) (by omega : 1 < k+5)).trans_le (hGrow k)
  have hStage (k : ℕ) : W.stage (R k) = k+3 :=
    hAt k (R k) ⟨le_rfl, hNext k⟩
  have hD : StrictMono d := strictMono_nat_of_lt_succ fun k =>
    (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).lt_iff_lt.mp (hNext k)
  have hTop : Tendsto R atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hD.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hTop.eventually_ge_atTop (Real.exp (32*B)))
  have hBandTop := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 98/100)
  have hFloor := (W.unbounded.comp hBandTop).eventually_ge_atTop (N+5)
  filter_upwards [eventually_gt_atTop (0:ℝ), hFloor] with L hL hFloor
  intro i hi
  let j := W.stage (scale i)
  let k := j-5
  have hLate : N+5 ≤ j := hFloor.trans (W.increasing hi.band.1)
  have hk : k+5 = j := Nat.sub_add_cancel (by omega)
  have hkN : N ≤ k := by omega
  have hBefore : R (k+1) ≤ scale i := by
    by_contra! h
    have hOrder := W.increasing h.le
    rw [hStage] at hOrder
    change j ≤ k+1+3 at hOrder
    omega
  have hExp := Real.log_le_log (Real.exp_pos _) (hN k hkN)
  rw [Real.log_exp] at hExp
  have hWide : (j : ℝ) * Real.log (R k) ≤ 32 * Real.log L := by
    have hRadius : (R k)^(k+5) ≤ L^(32:ℝ) := ((hGrow k).trans hBefore).trans hi.band.2
    have hlog := Real.log_le_log (pow_pos (zero_lt_one.trans (hR k)) _) hRadius
    rw [Real.log_pow, Real.log_rpow hL, hk] at hlog
    exact hlog
  have hPay := (mul_le_mul_of_nonneg_left hExp (Nat.cast_nonneg j)).trans hWide
  change B * (j:ℝ) ≤ Real.log L
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 32)
  calc
    32 * (B * (j:ℝ)) = (j:ℝ) * (32*B) := by ring
    _ ≤ 32 * Real.log L := hPay

/-- The margin floor divided by two dominates each inverse power,
uniformly over lists whose dyads satisfy the near-scale bounds. -/
theorem high_planck_margin {W : Windows} (hW : TrialOnsets W) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ L : ℝ in atTop, ∀ I : Finset ℕ, (∀ i ∈ I, HighNearScale W L i) →
      L^(-ξ) ≤ trialOrderedMarginFloor I (fun i => trialOrderedStageGamma (W.stage (scale i))) / 2 := by
  have hHalf : 0 < ξ/2 := half_pos hξ
  filter_upwards [eventually_ge_atTop (1:ℝ), high_planck_stage_log hW (1000/ξ),
    (tendsto_rpow_atTop hHalf).eventually_ge_atTop 2] with L hL hRate hLarge
  intro I hNear
  let γ (i : ℕ) := trialOrderedStageGamma (W.stage (scale i))
  have hL₀ := zero_lt_one.trans_le hL
  have hEach (i : ℕ) (hi : i ∈ I) : L^(-(ξ/2)) ≤ γ i := by
    let j := W.stage (scale i)
    have hCoeff : (1000/ξ)*(ξ/2) = 500 := by
      field_simp
      norm_num
    have hPay : 500 * (j:ℝ) ≤ (ξ/2)*Real.log L := by
      have h := mul_le_mul_of_nonneg_right (hRate i (hNear i hi)) hHalf.le
      change ((1000/ξ)*(j:ℝ))*(ξ/2) ≤ _ at h
      simpa only [mul_right_comm (1000/ξ) (j:ℝ), hCoeff, mul_comm (Real.log L) (ξ/2)] using h
    have hj : (j:ℝ)^(3/4:ℝ) ≤ (j:ℝ) := by
      rcases Nat.eq_zero_or_pos j with hj | hj
      · simp only [hj, Nat.cast_zero, Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0), le_refl]
      · calc
          _ ≤ (j:ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hj) (by norm_num)
          _ = _ := Real.rpow_one _
    have hGamma := (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 500)).trans hPay
    change L^(-(ξ/2)) ≤ trialOrderedStageGamma j
    rw [Real.rpow_def_of_pos hL₀, stageGamma_eq_exp]
    exact Real.exp_le_exp.mpr (by linarith only [hGamma])
  have hMin : L^(-(ξ/2)) ≤ trialOrderedMarginFloor I γ := by
    unfold trialOrderedMarginFloor
    apply Finset.le_min'
    intro t ht
    rcases Finset.mem_insert.mp ht with h | h
    · rw [h, ← Real.rpow_zero L]
      exact Real.rpow_le_rpow_of_exponent_le hL (neg_nonpos.mpr hHalf.le)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact hEach i hi
  have hAbsorb : 2*L^(-ξ) ≤ L^(-(ξ/2)) := calc
    _ ≤ L^(ξ/2) * L^(-ξ) := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hL₀, show ξ/2 + -ξ = -(ξ/2) by ring]
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by simpa only [mul_comm (L^(-ξ)) 2] using hAbsorb.trans hMin)

end QG.Scalar.Fields
