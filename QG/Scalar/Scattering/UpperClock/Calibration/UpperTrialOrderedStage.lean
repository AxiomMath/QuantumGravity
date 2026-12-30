import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasured
import QG.Canonical.CellRegion

/-! The stage values and the two distinct lower edges of the classical middle. -/

noncomputable section
open MeasureTheory Set
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion

def trialOrderedStageHeight (b : ℕ) : ℝ := max 4 (Real.log (2 + (b : ℝ)))

def trialOrderedStageGamma (j : ℕ) : ℝ := (bandScale j) ^ (-500 : ℤ)

def trialOrderedStageAccuracy (j : ℕ) : ℝ := Real.exp (-8 * (j : ℝ) ^ 4)

def trialOrderedStageBias (j : ℕ) : ℝ :=
  3 * Real.exp (-(j : ℝ)) / (1 - 3 * Real.exp (-(j : ℝ)))

def trialOrderedStageBeta (a : ℝ) (j : ℕ) : ℝ := Real.sqrt a * Real.exp (-(j : ℝ) / 2)

theorem trialOrderedStageGamma_pos (j : ℕ) : 0 < trialOrderedStageGamma j := by
  unfold trialOrderedStageGamma bandScale
  positivity

theorem trialOrderedStageGamma_mem_Icc (j : ℕ) : trialOrderedStageGamma j ∈ Icc (0 : ℝ) 1 := by
  have hP : 1 ≤ bandScale j := Real.one_le_exp (by positivity)
  refine ⟨(trialOrderedStageGamma_pos j).le, ?_⟩
  rw [trialOrderedStageGamma, zpow_neg]
  change ((bandScale j) ^ (500 : ℕ))⁻¹ ≤ 1
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hP)

/-- The copy index rescales the lower step, leaving the upper turning profile fixed. -/
def trialOrderedStageTaper (F : Profiles) (j : ℕ) (i : Fin 2) (ω : ℝ) : ℝ :=
  if ω ≤ 0 then 0 else
    F.step (ω * Real.exp ((j : ℝ) ^ 4) / ((i.val : ℝ) + 1)) *
      Real.cos (F.turn ((Real.log ω - 8 * Real.log (bandScale j)) / (8 * Real.log (bandScale j))))

theorem trialOrderedStageTaper_measurable (F : Profiles) (j : ℕ) (i : Fin 2) :
    Measurable (trialOrderedStageTaper F j i) := by
  unfold trialOrderedStageTaper
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
  exact ((F.stepSmooth 0).continuous.measurable.comp ((measurable_id.mul_const _).div_const _)).mul
    (Real.measurable_cos.comp ((F.turnSmooth 0).continuous.measurable.comp
      ((Real.measurable_log.sub_const _).div_const _)))

theorem trialOrderedStageTaper_mem_Icc (F : Profiles) (j : ℕ) (i : Fin 2) (ω : ℝ) :
    trialOrderedStageTaper F j i ω ∈ Icc (0 : ℝ) 1 := by
  by_cases hω : ω ≤ 0
  · simp [trialOrderedStageTaper, hω]
  rw [trialOrderedStageTaper, ite_eq_right hω]
  have hStep := F.stepRange (ω * Real.exp ((j : ℝ) ^ 4) / ((i.val : ℝ) + 1))
  have hTurn := F.turnRange ((Real.log ω - 8 * Real.log (bandScale j)) /
    (8 * Real.log (bandScale j)))
  have hCos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    ((neg_nonpos.mpr Real.pi_div_two_pos.le).trans hTurn.1) hTurn.2
  exact ⟨mul_nonneg hStep.1 hCos,
    (mul_le_mul hStep.2 (Real.cos_le_one _) hCos zero_le_one).trans_eq (one_mul _)⟩

def trialOrderedStageCopies (c : Constants) (F : Profiles) (j : ℕ)
    (mass extra reserve profile : Fin 2 → ℝ) (i : Fin 2) : TrialOrderedClassicalCopy where
  taper k := trialOrderedStageTaper F j i (omega c 1 k)
  mass := mass i
  extraEnergy := extra i
  reserveEnergy := reserve i
  reserveProfile := profile i

/-- The measured estimate at the literal stage parameters and lower edges.
Compressed bounds and the polynomial's local range and accuracy supply the cone margin. -/
theorem trialOrderedStage_cone (c : Constants) (F : Profiles) {j b : ℕ} (hj : 3 ≤ j)
    {y : Amp} (hy : Amplitude y) {a pCap : ℝ} (ha : 0 < a)
    (hv : normAmp y ^ 2 ∈ Icc (a / 2) (2 * a))
    (φ χ clip : ℝ → ℝ) (H : ℝ[X]) (mass extra reserve profile : Fin 2 → ℝ)
    (hφzero : ∀ x ≤ 1 / 16, φ x = 0)
    (hχzero : ∀ x ≤ 0, χ x = 0) (hχrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hClip : ∀ x ≤ 4 * a, clip x = 1)
    (hH : ∀ i, H.eval (trialOrderedMeasuredSlack a (trialOrderedStageHeight b) clip y
      (trialOrderedStageCopies c F j mass extra reserve profile i)) ∈ Icc (0 : ℝ) 1)
    (hApprox : ∀ i, let h := trialOrderedStageHeight b
      let L := trialOrderedMeasuredSlack a h clip y
        (trialOrderedStageCopies c F j mass extra reserve profile i)
      |H.eval L - χ (h * L / a ^ 3 - 1)| ≤ trialOrderedStageAccuracy j)
    (hP : -((normAmp y ^ 2) ^ 2 * trialOrderedPhysicalDefect y) ≤ mass 0)
    (hCap : ∀ i, |mass i| ≤ pCap * a ^ 3)
    (hE : ∀ i, |extra i| ≤ (4 * a) ^ 3)
    (hEν : ∀ i, |reserve i| ≤ (4 * a) ^ 3 / (b : ℝ))
    (hA : ∀ i, |profile i| ≤ 1)
    (hExterior : pCap + (trialOrderedStageBias j * pCap + 64 * trialOrderedStageBeta a j + 64 / b)
      ≤ 7 / 18432)
    (hFar : trialOrderedStageGamma j * pCap +
      (trialOrderedStageBias j * pCap + 64 * trialOrderedStageBeta a j + 64 / b) +
      4 * trialOrderedStageGamma j ≤ 1 / trialOrderedStageHeight b)
    (hNear : 2 * trialOrderedStageGamma j * trialOrderedStageAccuracy j * pCap +
      trialOrderedStageAccuracy j ^ 2 *
        (trialOrderedStageBias j * pCap + 64 * trialOrderedStageBeta a j + 64 / b) ≤
      trialOrderedStageGamma j / (8 * trialOrderedStageHeight b)) :
    -(1 - trialOrderedStageGamma j / 2) * ((normAmp y ^ 2) ^ 2 * trialOrderedPhysicalDefect y) ≤
      trialOrderedMeasuredTwo a (trialOrderedStageHeight b) (trialOrderedStageBias j)
        (trialOrderedStageGamma j) (trialOrderedStageBeta a j) φ χ clip H y
        (trialOrderedStageCopies c F j mass extra reserve profile) := by
  have hh : 0 < trialOrderedStageHeight b :=
    (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hExp : (3 : ℝ) ≤ Real.exp j := by linarith [Real.add_one_le_exp (j : ℝ)]
  have hDen : 0 ≤ 1 - 3 * Real.exp (-(j : ℝ)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact sub_nonneg.mpr ((div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [one_mul]))
  have hBias : 0 ≤ trialOrderedStageBias j := by
    unfold trialOrderedStageBias
    exact div_nonneg (by positivity) hDen
  have hβ : 0 ≤ trialOrderedStageBeta a j := by
    unfold trialOrderedStageBeta
    positivity
  have hOmega : Measurable (omega c 1) := by unfold omega; fun_prop
  refine trialOrderedMeasuredTwo_cone hy ha hh hv (trialOrderedStageGamma_mem_Icc j) φ χ clip H
    (trialOrderedStageCopies c F j mass extra reserve profile)
    (fun i => (trialOrderedStageTaper_measurable F j i).comp hOmega)
    (fun i k => trialOrderedStageTaper_mem_Icc F j i (omega c 1 k))
    hφzero hχzero hχrange hClip hH hApprox hP hCap ?_ hExterior hFar hNear
  intro i
  exact trialOrderedCorrection_cap hBias hβ (hCap i) (hE i) (hEν i) (hA i)

end QG.Scalar.Scattering
