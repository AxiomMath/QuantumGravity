import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpTail
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace QG.Scalar.Fields
open Set
set_option autoImplicit false

open ContinuousLinearMap

private theorem frame_duhamel_exp_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro u
  simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_apply_eq_self] using
    flight_frame_exp_tail A u 0

theorem flight_frame_duhamel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (u : E)
    {v w : ℝ → E} (hv : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt v (w s) s)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ s ∈ Icc (0:ℝ) 1, ‖w s - A (v s)‖ ≤ M) :
    ‖NormedSpace.exp A u - v 1‖ ≤ Real.exp ‖A‖ * (‖u - v 0‖ + M) := by
  let P (s : ℝ) : E →L[ℝ] E := NormedSpace.exp ((1 - s) • A)
  let f (s : ℝ) := P s (v s)
  let df (s : ℝ) := P s (w s - A (v s))
  have hf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt f (df s) s := by
    have hTime : HasDerivAt (fun r : ℝ => 1 - r) (-1) s := (hasDerivAt_id' s).const_sub 1
    have hP : HasDerivAt P (-(P s * A)) s := by
      simpa only [P, Function.comp_def, neg_smul, one_smul] using
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (1 - s)).scomp s hTime
    simpa only [f, df, neg_apply, mul_apply_eq_comp, map_sub, neg_add_eq_sub] using
      hP.clm_apply (hv s hs)
  have hPBound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖P s‖ ≤ Real.exp ‖A‖ := by
    apply (frame_duhamel_exp_norm ((1 - s) • A)).trans
    apply Real.exp_le_exp.mpr
    calc
      ‖(1 - s) • A‖ ≤ ‖1 - s‖ * ‖A‖ := norm_smul_le (1 - s) A
      _ ≤ ‖A‖ := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1)
  have hMean : ‖f 1 - f 0‖ ≤ Real.exp ‖A‖ * M := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := df)
      (fun s hs => (hf s hs).hasDerivWithinAt)
    intro s hs
    have hClosed := Ico_subset_Icc_self hs
    calc
      ‖df s‖ ≤ ‖P s‖ * ‖w s - A (v s)‖ := (P s).le_opNorm _
      _ ≤ ‖P s‖ * M := mul_le_mul_of_nonneg_left (h s hClosed) (norm_nonneg _)
      _ ≤ Real.exp ‖A‖ * M := mul_le_mul_of_nonneg_right (hPBound s hClosed) hM
  have hZero : f 0 = NormedSpace.exp A (v 0) := by
    simp only [f, P, sub_zero, one_smul]
  have hOne : f 1 = v 1 := by
    simp only [f, P, sub_self, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  rw [hZero, hOne, norm_sub_rev] at hMean
  calc
    ‖NormedSpace.exp A u - v 1‖ ≤
        ‖NormedSpace.exp A (u - v 0)‖ + ‖NormedSpace.exp A (v 0) - v 1‖ := by
      rw [map_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Real.exp ‖A‖ * ‖u - v 0‖ + Real.exp ‖A‖ * M :=
      add_le_add (((NormedSpace.exp A).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (frame_duhamel_exp_norm A) (norm_nonneg _))) hMean
    _ = _ := (mul_add ..).symm

end QG.Scalar.Fields
