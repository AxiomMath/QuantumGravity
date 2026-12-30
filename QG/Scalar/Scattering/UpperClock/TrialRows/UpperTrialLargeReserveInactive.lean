import QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma

/-! The four hard legs and the tiny spectators of the large-count reserve
both lie outside the active energy band on every incident dyad. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition
open scoped Topology

namespace QG.Scalar.Scattering

open Canonical.CellRegion Canonical.RadialDelay
open Canonical.UpperClock (freeReserve)
open private omega_eq_scale_legEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma
open private delayCellEnd_le_coarse from QG.Scalar.Scattering.UpperClock.Operators.UpperDelayProtection

/-- Every physical reserve direction is inactive when the reserve start
pays the small-leg separation for the selected soft radius. -/
theorem freeReserve_not_activeSet {c : Constants} {M : UpperMesh}
    (C : Canonical.CellReserve.Blocks M) (W : Windows) (F : Profiles) {start : ℝ}
    (hA : C.a ≤ 4) (hFloor : 16 ≤ C.Eres) (hSoft : 16/C.a ≤ C.Eres)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    (hSlow : ∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r))
    {n : ℕ} {k : Shell n} (hk : freeReserve c C k) :
    k ∉ activeSet c W F C.a start C.trialPower n := by
  rintro ⟨i, hi, hI⟩
  obtain ⟨j, hj, hCell, hFour | ⟨m, _, _, _, _, hHard⟩⟩ := hk
  · have hn := hI.2.2.1
    omega
  let r := scale i
  let h := fun l : Fin n => legEnergy c (k l)
  let E := energy c k
  let d := C.d j
  let stage := W.stage r
  let tiny := Finset.univ.filter fun l => h l < d^(-4 : ℤ)
  have hr : 0 < r := by unfold r scale; positivity
  have hr₁ : 1 ≤ r := by unfold r scale; exact one_le_pow₀ (by norm_num)
  have hScale : scale C.trialPower ≤ r :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi
  have hTrial : C.Eres ≤ r := by
    change C.a * scale C.trialPower / 4 ≤ r
    refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr ?_
    have hs : 0 ≤ scale C.trialPower := by unfold scale; positivity
    exact (mul_le_mul_of_nonneg_right hA hs).trans (by nlinarith only [hScale])
  have hE : C.Eres ≤ E := hj.trans hCell.1
  have hEd : E ≤ d := hCell.2.le.trans (delayCellEnd_le_coarse C j)
  have hd : 16 ≤ d := hFloor.trans (hE.trans hEd)
  have hd₀ : 0 < d := by linarith
  have had : 16 ≤ C.a*d := by
    have hprice := (div_le_iff₀ C.a_pos).mp (hSoft.trans (hE.trans hEd))
    linarith only [hprice]
  have hLower : C.a/2 ≤ E/r := hI.2.2.2.1.1
  have hrBound : r ≤ d^2/8 := by
    have hrd : (C.a/2)*r ≤ d := ((le_div_iff₀ hr).mp hLower).trans hEd
    apply le_of_not_gt
    intro hlarge
    have hmul := mul_lt_mul_of_pos_left hlarge (div_pos C.a_pos (by norm_num : (0 : ℝ) < 2))
    have hD := mul_le_mul_of_nonneg_right had hd₀.le
    nlinarith only [hmul, hD, hrd]
  have hs : (stage : ℝ) ≤ 1+r := by
    have hh := hSlow r hTrial
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1+r by positivity)
    linarith
  have hs₀ : 0 < (stage : ℝ) := by
    exact_mod_cast (show 0 < stage from (by decide : 0 < 3).trans_le (hStage r hr))
  have hh (l : Fin n) : F.lambda stage (omega c r (k l)) = 0 := by
    apply Classical.byContradiction
    intro hn
    have hm := F.lambdaSupport stage (hStage r hr) (subset_tsupport _ hn)
    change omega c r (k l) ∈ Ioo ((2 * (stage : ℝ))⁻¹) (stage : ℝ) at hm
    rw [omega_eq_scale_legEnergy] at hm
    change (2 * (stage : ℝ))⁻¹ < r * h l ∧ r * h l < (stage : ℝ) at hm
    by_cases ht : l ∈ tiny
    · have hTiny : h l < (d^4)⁻¹ := by
        have h' := (Finset.mem_filter.mp ht).2
        change h l < d ^ (-4 : ℤ) at h'
        rwa [show (-4 : ℤ) = -(4 : ℤ) by rfl, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
          zpow_natCast] at h'
      have ht₀ : 0 ≤ h l := legEnergy_nonneg c (k l)
      have hw : r * h l ≤ (d^2/8) * (d^4)⁻¹ :=
        mul_le_mul hrBound hTiny.le ht₀ (by positivity)
      have hhStage : 2 * (stage : ℝ) ≤ d^2/2 := by nlinarith only [hs, hrBound, hd]
      have hp := mul_le_mul hhStage hw (mul_nonneg hr.le ht₀) (by positivity : 0 ≤ d^2/2)
      have hsmall : (d^2/2) * (d^2/8 * (d^4)⁻¹) ≤ 1 := by
        rw [inv_eq_one_div]
        field_simp
        nlinarith only [sq_nonneg (d^2)]
      have hpos : 0 < 2*(stage : ℝ) := by positivity
      have hl := (div_lt_iff₀ hpos).mp (show 1 / (2*(stage : ℝ)) < r*h l by
        simpa only [one_div] using hm.1)
      have hprod := hp.trans hsmall
      linarith only [hl, hprod]
    · have hl : E/8 < h l := (hHard l ht).1
      have hTwo : 2 ≤ h l := by linarith only [hFloor.trans hE, hl]
      have hLarge := mul_le_mul_of_nonneg_left hTwo hr.le
      linarith only [hLarge, hr₁, hs, hm.2]
  have hU : U c F stage r k = 0 := by
    unfold U weightedEnergy
    simp only [hh, zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero, Finset.sum_const_zero, zero_div]
  have hu := hI.2.2.2.2.1
  change C.a/8 ≤ U c F stage r k at hu
  rw [hU] at hu
  linarith only [C.a_pos, hu]

end QG.Scalar.Scattering
