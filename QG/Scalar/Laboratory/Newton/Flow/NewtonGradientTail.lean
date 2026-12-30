import QG.Scalar.Laboratory.Newton.Densities.NewtonDensityGradientLimit
import Mathlib.Analysis.SpecificLimits.Normed

/-! The geometric error of the inclusive Taylor cutoff for the physical gradient. -/

noncomputable section

open scoped ENNReal NNReal

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private trialTaylorCoeff_eq from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorBounds

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

/-- The order-`j⁴ - 1` gradient polynomial has an exponentially small
remainder on one common closed ball in the strong free space. -/
theorem newton_gradient_tail (c : Constants) :
    let G := (trialEinsteinPhysicalGradient c).gradient
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {j : ℕ}, 3 ≤ j → ∀ z : ↥freeSpace, ‖z‖ ≤ r →
      ‖trialTaylorCutoff G ((j ^ 4 - 2) + 1) z - G z‖ ≤ C * Real.exp (-((j : ℝ) ^ 4)) := by
  intro G
  have hG : AnalyticAt ℝ G 0 := (trialEinsteinPhysicalGradient c).analytic
  obtain ⟨p, R, hSeries⟩ := hG
  obtain ⟨s, hs₀, hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hSeries.r_pos
  have hs' : 0 < s := by exact_mod_cast hs₀
  have hs : 0 < (s : ℝ) := by exact_mod_cast hs'
  obtain ⟨A, hA, hCoeff⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hs' (hsR.trans_le hSeries.r_le)
  let q := Real.exp (-1)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hDenom : 0 < 1 - q := sub_pos.mpr hq₁
  refine ⟨(s : ℝ) * q, A * (1 - q)⁻¹, mul_pos hs hq₀, mul_pos hA (inv_pos.mpr hDenom), ?_⟩
  intro j hj z hz
  have hz' : z ∈ Metric.eball (0 : ↥freeSpace) (s : ℝ≥0∞) := by
    rw [mem_eball_zero_iff, enorm_lt_coe]
    exact hz.trans_lt (mul_lt_of_lt_one_right hs hq₁)
  let a (k : ℕ) := p k (fun _ => z)
  have ha : HasSum a (G z) := by
    simpa only [zero_add] using hSeries.hasSum (Metric.eball_subset_eball hsR.le hz')
  have hTerm (k : ℕ) : ‖a k‖ ≤ A * q ^ k := calc
    _ ≤ ‖p k‖ * ‖z‖ ^ k := by
      simpa only [a, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (p k).le_opNorm (fun _ => z)
    _ ≤ (A / (s : ℝ) ^ k) * ((s : ℝ) * q) ^ k :=
      mul_le_mul (hCoeff k) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
        (div_nonneg hA.le (pow_nonneg hs.le _))
    _ = A * q ^ k := by rw [mul_pow]; field_simp [hs.ne']
  have hn : 2 ≤ j ^ 4 := (by norm_num : 2 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left hj _)
  have hCut : (j ^ 4 - 2) + 1 + 1 = j ^ 4 := by omega
  have hPoly : trialTaylorCutoff G ((j ^ 4 - 2) + 1) z = ∑ k ∈ Finset.range (j ^ 4), a k := by
    simp only [trialTaylorCutoff, trialTaylorCoeff_eq hSeries, hCut, a]
  rw [hPoly, norm_sub_rev]
  have hSplit := ha.summable.sum_add_tsum_nat_add (j ^ 4)
  rw [ha.tsum_eq] at hSplit
  rw [← hSplit, add_sub_cancel_left]
  have hMajorEq (k : ℕ) : A * q ^ (k + j ^ 4) = (A * q ^ (j ^ 4)) * q ^ k := by
    rw [pow_add, ← mul_assoc, mul_right_comm A]
  have hGeo : Summable (fun k : ℕ => A * q ^ (k + j ^ 4)) := by
    simpa only [hMajorEq] using
      (summable_geometric_of_lt_one hq₀.le hq₁).mul_left (A * q ^ (j ^ 4))
  have hNorms : Summable (fun k : ℕ => ‖a (k + j ^ 4)‖) :=
    hGeo.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hTerm (k + j ^ 4))
  calc
    _ ≤ ∑' k : ℕ, ‖a (k + j ^ 4)‖ := norm_tsum_le_tsum_norm hNorms
    _ ≤ ∑' k : ℕ, A * q ^ (k + j ^ 4) := hNorms.tsum_le_tsum (fun k => hTerm _) hGeo
    _ = ∑' k : ℕ, (A * q ^ (j ^ 4)) * q ^ k := tsum_congr hMajorEq
    _ = (A * (1 - q)⁻¹) * Real.exp (-((j : ℝ) ^ 4)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀.le hq₁, mul_right_comm A]
      congr 1
      dsimp only [q]
      rw [← Real.exp_nat_mul, Nat.cast_pow, mul_neg_one]

end QG.Scalar.Laboratory
