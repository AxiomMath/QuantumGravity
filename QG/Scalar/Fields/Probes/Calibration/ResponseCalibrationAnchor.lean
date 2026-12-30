import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationAnnuli
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularCap
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledNormalizer

/-! Uniform annular support for the two large slots of the installed
calibration cubic on its conserving momentum plane. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Scattering.ParticleCalibration

private theorem calibrationAnchor_slots {k : Shell 3} (hk : ∑ i, k i = 0)
    (hρ : (dyadicCut 0).rho (Real.sqrt (∑ i, ‖k i‖ ^ 2)) ≠ 0) :
    (∀ i, ‖k i‖ < 2) ∧ ∃ i j : Fin 3, i ≠ j ∧ 1/8 < ‖k i‖ ∧ 1/8 < ‖k j‖ := by
  have hs := (dyadicCut 0).support (subset_tsupport _ (Function.mem_support.mpr hρ))
  have hSq : 0 ≤ ∑ i : Fin 3, ‖k i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSqRoot := Real.sq_sqrt hSq
  constructor
  · intro i
    have hOne := Finset.single_le_sum (f := fun j => ‖k j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) <|
      hOne.trans_lt (hSqRoot ▸ pow_lt_pow_left₀ hs.2 (Real.sqrt_nonneg _) two_ne_zero)
  · by_contra! hPair
    have hQuarter (i : Fin 3) : ‖k i‖ ≤ 1/4 := by
      by_cases hi : 1/8 < ‖k i‖
      · let S := (Finset.univ : Finset (Fin 3)).erase i
        have hSum : (∑ j ∈ S, k j) + k i = 0 := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hk]
        have hiEq : k i = -(∑ j ∈ S, k j) := eq_neg_of_add_eq_zero_right hSum
        rw [hiEq, norm_neg]
        calc
          _ ≤ ∑ j ∈ S, ‖k j‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ S, (1/8 : ℝ) := Finset.sum_le_sum fun j hj =>
            hPair i j (Finset.mem_erase.mp hj).1.symm hi
          _ = 1/4 := by
            dsimp only [S]
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i)]
            norm_num
      · exact (le_of_not_gt hi).trans (by norm_num)
    have hSum : (∑ i, ‖k i‖ ^ 2) ≤ 3/16 := calc
      _ ≤ ∑ _ : Fin 3, (1/4 : ℝ)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hQuarter i) 2
      _ = _ := by norm_num
    have hLo := pow_lt_pow_left₀ hs.1 (by norm_num : 0 ≤ (1/2 : ℝ)) (by decide : 2 ≠ 0)
    rw [hSqRoot] at hLo
    norm_num at hLo
    linarith

/-- Each assigned scattering annulus has one literal integer dyadic exponent and belongs to
the retained band of the normalizer. -/
theorem responseCalibration_assignedRing {stage : ℕ} (i : Index stage) :
    let e := (i.val : ℤ) - (responseCalibrationWidth stage : ℤ)
    e ∈ responseCalibrationRetainedRings stage ∧ radius i = (2 : ℝ)^e := by
  intro e
  have hi : i.val < 2 * responseCalibrationWidth stage := by
    rw [responseCalibrationWidth_eq_clog]
    exact i.isLt
  constructor
  · apply Finset.mem_Ico.mpr
    dsimp only [e]
    omega
  · rw [show e = (i.val : ℤ) - (responseCalibrationWidth stage : ℤ) from rfl,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    simp only [radius, width, responseCalibrationWidth_eq_clog]

/-- A nonvanishing literal plane mask has two large slots in the fixed
five dyadic annuli with exponents `-4,…,0`. Every slot has radius below two. -/
theorem responseCalibration_assignedMask_anchors {stage : ℕ} (s : Fin 3 → Index stage)
    {k : Shell 3} (hk : ∑ i, k i = 0) (hMask : (assignedMask s).value k ≠ 0) :
    let e (i : Fin 3) := ((s i).val : ℤ) - (responseCalibrationWidth stage : ℤ)
    (∀ i, radius (s i) < 2) ∧ ∃ i j : Fin 3, i ≠ j ∧
      e i ∈ Finset.Ico (-4 : ℤ) 1 ∧ e j ∈ Finset.Ico (-4 : ℤ) 1 := by
  intro e
  let A : Set (Shell 3) := {p | ∀ i, p i ∈ annulus (s i)}
  let f (p : Shell 3) := (dyadicCut 0).rho (Real.sqrt (∑ i, ‖p i‖ ^ 2)) *
    ∏ i, Scattering.step ((stage : ℝ)^100 * ‖p i‖)
  change A.indicator f k ≠ 0 at hMask
  have hA : k ∈ A := by
    by_contra h
    exact hMask (indicator_of_notMem h f)
  have hρ : (dyadicCut 0).rho (Real.sqrt (∑ i, ‖k i‖ ^ 2)) ≠ 0 := by
    intro h
    apply hMask
    rw [indicator_of_mem hA]
    dsimp only [f]
    rw [h, zero_mul]
  obtain ⟨hUpper,i,j,hij,hi,hj⟩ := calibrationAnchor_slots hk hρ
  have hu (i : Fin 3) : radius (s i) < 2 := (hA i).1.trans_lt (hUpper i)
  have hMem (t : Fin 3) (ht : 1/8 < ‖k t‖) : e t ∈ Finset.Ico (-4 : ℤ) 1 := by
    apply Finset.mem_Ico.mpr
    have ht₁ : (2 : ℝ)^(e t) = radius (s t) := (responseCalibration_assignedRing (s t)).2.symm
    have hLow : (1/16 : ℝ) < radius (s t) := by
      have hAnn : ‖k t‖ < 2 * radius (s t) := (hA t).2
      linarith
    have hLo : (2 : ℝ)^(-4 : ℤ) ≤ (2 : ℝ)^(e t) := by
      rw [ht₁]
      convert hLow.le using 1
      norm_num
    have hHi : (2 : ℝ)^(e t) < (2 : ℝ)^(1 : ℤ) := by
      simpa only [ht₁, zpow_one] using hu t
    exact ⟨(zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hLo,
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hHi⟩
  exact ⟨hu,i,j,hij,hMem i hi,hMem j hj⟩

/-- Every late calibration stage retains the same five anchor annuli. -/
theorem responseCalibration_anchorRings_subset {stage : ℕ} (h : 3 ≤ stage) :
    Finset.Ico (-4 : ℤ) 1 ⊆ responseCalibrationRetainedRings stage := by
  have hWidth : 3 < responseCalibrationWidth stage := by
    rw [responseCalibrationWidth_eq_clog, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    exact (show 2^3 < 3^128 by decide).trans_le (Nat.pow_le_pow_left h 128)
  intro e he
  obtain ⟨h₀,h₁⟩ := Finset.mem_Ico.mp he
  apply Finset.mem_Ico.mpr
  omega

end QG.Scalar.Fields
