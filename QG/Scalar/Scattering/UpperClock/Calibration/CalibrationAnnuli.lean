import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGate
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationMultiplier
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPlaneMask
import QG.Boson.Dyadic
import Mathlib.Order.Interval.Set.Union

/-! Half-open dyadic annuli and their assigned calibration masks. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

abbrev Index (j : ℕ) := Fin (2 * Nat.clog 2 (j^128))

def radius {j : ℕ} (i : Index j) : ℝ := (2 : ℝ)^i.val / width j

def annulus {j : ℕ} (i : Index j) : Set Space3 :=
  (fun k => ‖k‖) ⁻¹' Ico (radius i) (2*radius i)

theorem radius_pos {j : ℕ} (i : Index j) : 0 < radius i :=
  div_pos (by positivity) (width_pos j)

private theorem radius_succ {j : ℕ} (i : Index j) :
    2 * radius i = (2:ℝ)^(i.val+1) / width j := by
  rw [radius, pow_succ' (2:ℝ) i.val, mul_div_assoc]

private theorem radius_last (j : ℕ) :
    (2:ℝ)^(2 * Nat.clog 2 (j^128)) / width j = width j := by
  rw [Nat.mul_comm 2, pow_mul]
  change (width j)^2 / width j = width j
  rw [pow_two, mul_div_cancel_right₀ _ (width_pos j).ne']

theorem annulus_measurable {j : ℕ} (i : Index j) : MeasurableSet (annulus i) :=
  measurableSet_Ico.preimage measurable_id.norm

theorem annulus_radial {j : ℕ} (i : Index j) (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    R k ∈ annulus i ↔ k ∈ annulus i := by
  simp only [annulus, mem_preimage, R.norm_map]

theorem annulus_subset_unitBand {j : ℕ} (i : Index j) : annulus i ⊆ unitBand j := by
  intro k hk
  change ‖k‖ ∈ Ico (radius i) (2*radius i) at hk
  change ‖k‖ ∈ Ico (width j)⁻¹ (width j)
  have hlo : (width j)⁻¹ ≤ radius i := by
    rw [← one_div, radius]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (width_pos j).le
  have hhi : 2 * radius i ≤ width j := calc
    _ = (2:ℝ)^(i.val+1) / width j := radius_succ i
    _ ≤ (2:ℝ)^(2 * Nat.clog 2 (j^128)) / width j :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) i.isLt) (width_pos j).le
    _ = _ := radius_last j
  exact ⟨hlo.trans hk.1, hk.2.trans_le hhi⟩

private theorem annulus_disjoint_of_lt {j : ℕ} {i t : Index j} (h : i < t) :
    Disjoint (annulus i) (annulus t) := by
  have hr : 2 * radius i ≤ radius t := by
    rw [radius_succ, radius]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (width_pos j).le
  refine Set.disjoint_left.mpr fun k hk ht => ?_
  change ‖k‖ ∈ Ico (radius i) (2*radius i) at hk
  change ‖k‖ ∈ Ico (radius t) (2*radius t) at ht
  exact (not_lt_of_ge (hr.trans ht.1)) hk.2

theorem annulus_pairwise_disjoint (j : ℕ) :
    Pairwise fun (i t : Index j) => Disjoint (annulus i) (annulus t) := by
  intro i t hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact annulus_disjoint_of_lt h
  · exact (annulus_disjoint_of_lt h).symm

theorem unitBand_eq_iUnion_annulus (j : ℕ) : unitBand j = ⋃ i : Index j, annulus i := by
  refine Subset.antisymm ?_ (iUnion_subset fun i => annulus_subset_unitBand i)
  intro k hk
  let N := 2 * Nat.clog 2 (j^128)
  let a (i : ℕ) : ℝ := (2:ℝ)^i / width j
  have ha₀ : a 0 = (width j)⁻¹ := by simp [a]
  have haN : a N = width j := radius_last j
  have hk' : ‖k‖ ∈ Ico (a 0) (a N) := by rw [ha₀, haN]; exact hk
  have hs := Ico_subset_biUnion_Ico N a hk'
  simp only [mem_iUnion, Finset.mem_range] at hs
  obtain ⟨i, hi, hki⟩ := hs
  let I : Index j := ⟨i, hi⟩
  refine mem_iUnion.mpr ⟨I, ?_⟩
  change ‖k‖ ∈ Ico (radius I) (2*radius I)
  rw [radius_succ]
  exact hki

private theorem dyadicRho_le_one (r : ℝ) : (Boson.dyadicCut 0).rho r ≤ 1 := by
  change Real.smoothTransition (2 * (2 * r - 5/4)) -
    Real.smoothTransition (2 * (r - 5/4)) ≤ 1
  exact (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)

def assignedMask {j : ℕ} (s : Fin 3 → Index j) : PlaneMask where
  value := {k : Shell 3 | ∀ i, k i ∈ annulus (s i)}.indicator fun k =>
    (Boson.dyadicCut 0).rho (Real.sqrt (∑ i, ‖k i‖^2)) *
      ∏ i, step ((j:ℝ)^100 * ‖k i‖)
  measurable := by
    have hA : MeasurableSet {k : Shell 3 | ∀ i, k i ∈ annulus (s i)} := by
      rw [show {k : Shell 3 | ∀ i, k i ∈ annulus (s i)} =
        ⋂ i, (fun k : Shell 3 => k i) ⁻¹' annulus (s i) by
          ext k; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]]
      exact MeasurableSet.iInter fun i =>
        (annulus_measurable (s i)).preimage (measurable_pi_apply i)
    have hR : Continuous (fun k : Shell 3 => Real.sqrt (∑ i, ‖k i‖^2)) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
    have hP : Continuous (fun k : Shell 3 => ∏ i, step ((j:ℝ)^100 * ‖k i‖)) :=
      continuous_finsetProd _ fun i _ =>
        (step_smooth 0).continuous.comp (continuous_const.mul (continuous_apply i).norm)
    exact ((((Boson.dyadicCut 0).smooth 0).1.continuous.comp hR).mul hP).measurable.indicator hA
  bound k := by
    by_cases hk : k ∈ {k : Shell 3 | ∀ i, k i ∈ annulus (s i)}
    · rw [Set.indicator_of_mem hk]
      have hρ := (Boson.dyadicCut 0).positive (Real.sqrt (∑ i, ‖k i‖^2))
      have hP : 0 ≤ ∏ i : Fin 3, step ((j:ℝ)^100 * ‖k i‖) :=
        Finset.prod_nonneg fun i _ => Real.smoothTransition.nonneg _
      rw [abs_of_nonneg (mul_nonneg hρ hP)]
      exact (mul_le_of_le_one_right hρ (Finset.prod_le_one₀
        (fun i _ => Real.smoothTransition.nonneg _) (fun i _ => Real.smoothTransition.le_one _))).trans
        (dyadicRho_le_one _)
    · rw [Set.indicator_of_notMem hk, abs_zero]
      exact zero_le_one
  radial R k := by
    simp only [Set.indicator, mem_ofPred_eq, Function.comp_apply, annulus_radial, R.norm_map]
  lo := (width j)⁻¹
  hi := width j
  positive := inv_pos.mpr (width_pos j)
  support k hk i := by
    have hA : k ∈ {k : Shell 3 | ∀ i, k i ∈ annulus (s i)} := by
      by_contra h
      exact hk (Set.indicator_of_notMem h _)
    exact Ico_subset_Icc_self (annulus_subset_unitBand (s i) (hA i))

def pairTaper {j : ℕ} (t : Index j) : Space3 → ℝ :=
  (annulus t).indicator (fun k => min 1 (Real.sqrt ‖k‖)⁻¹)

theorem pairTaper_measurable {j : ℕ} (t : Index j) : Measurable (pairTaper t) :=
  (measurable_const.min (Real.continuous_sqrt.measurable.comp measurable_id.norm).inv).indicator
    (annulus_measurable t)

theorem pairTaper_bounds {j : ℕ} (t : Index j) (k : Space3) : pairTaper t k ∈ Icc 0 1 := by
  by_cases hk : k ∈ annulus t
  · rw [pairTaper, Set.indicator_of_mem hk]
    exact ⟨le_min zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _)), min_le_left _ _⟩
  · rw [pairTaper, Set.indicator_of_notMem hk]
    exact ⟨le_rfl, zero_le_one⟩

theorem pairTaper_compactSupport {j : ℕ} (t : Index j) : HasCompactSupport (pairTaper t) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) (width j))
  intro k hk
  have ht : k ∈ annulus t := by
    by_contra h
    exact (Function.mem_support.mp hk) (Set.indicator_of_notMem h _)
  rw [mem_closedBall_zero_iff]
  exact (annulus_subset_unitBand t ht).2.le

theorem pairTaper_radial {j : ℕ} (t : Index j) (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    pairTaper t (R k) = pairTaper t k := by
  simp only [pairTaper, Set.indicator, annulus_radial, R.norm_map]

end QG.Scalar.Scattering.ParticleCalibration
