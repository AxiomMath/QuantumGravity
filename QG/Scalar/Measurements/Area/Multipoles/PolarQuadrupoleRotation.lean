import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAnnularRotation

/-! Extend the momentum screen rotation to the finite amplitude space. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix

namespace QG.Scalar.Laboratory

open private rotate_matrix_screen from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAnnularRotation

private theorem screen_tensorParts {z : Amp} {k : Space3} (hz : Screen k (z k)) :
    let X := Matrix.of fun a b => (z k (tt a b)).re
    let Y := Matrix.of fun a b => (z k (tt a b)).im
    (X.IsSymm ∧ X.trace = 0 ∧ X *ᵥ k.ofLp = 0) ∧
      (Y.IsSymm ∧ Y.trace = 0 ∧ Y *ᵥ k.ofLp = 0) := by
  obtain ⟨hs,ht,hn⟩ := hz
  have hRow (a : Axis) : ∑ i, (k i : ℂ) * z k (tt a i) = 0 := by
    rw [← hn a]
    exact Finset.sum_congr rfl fun i _ => congrArg ((k i : ℂ) * ·) (hs a i)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · ext a b
    exact congrArg Complex.re (hs b a)
  · simpa only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum, Complex.zero_re]
      using congrArg Complex.re ht
  · ext a
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Pi.zero_apply,
      zero_mul, sub_zero, mul_comm] using congrArg Complex.re (hRow a)
  · ext a b
    exact congrArg Complex.im (hs b a)
  · simpa only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.im_sum, Complex.zero_im]
      using congrArg Complex.im ht
  · ext a
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, Pi.zero_apply,
      zero_mul, zero_add, mul_comm] using congrArg Complex.im (hRow a)

private theorem rotate_screen {z : Amp} {k : Space3} (hk : k ≠ 0)
    (hz : Screen k (z k)) : Screen k (rotateTensorAmplitude z k) := by
  let m := ‖k‖⁻¹ • k
  let R := Matrix.of (fun i j => (z k (tt i j)).re)
  let I := Matrix.of (fun i j => (z k (tt i j)).im)
  let PR := crossMatrix m * R
  let PI := crossMatrix m * I
  obtain ⟨⟨hRS,hRT,hRN⟩,⟨hIS,hIT,hIN⟩⟩ := screen_tensorParts hz
  obtain ⟨hRS',hRT',hRN'⟩ := rotate_matrix_screen hk hRS.eq hRT hRN
  obtain ⟨hIS',hIT',hIN'⟩ := rotate_matrix_screen hk hIS.eq hIT hIN
  change PRᵀ = PR at hRS'
  change PIᵀ = PI at hIS'
  have hRe (a b : Axis) : (rotateTensorAmplitude z k (tt a b)).re = PR a b := by
    simp [rotateTensorAmplitude, tt, PR, m, R, Matrix.mul_apply, Complex.mul_re, Complex.re_sum]
  have hIm (a b : Axis) : (rotateTensorAmplitude z k (tt a b)).im = PI a b := by
    simp [rotateTensorAmplitude, tt, PI, m, I, Matrix.mul_apply, Complex.mul_im, Complex.im_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    apply Complex.ext
    · rw [hRe, hRe]
      exact congrArg (fun A : Mat3 => A b a) hRS'
    · rw [hIm, hIm]
      exact congrArg (fun A : Mat3 => A b a) hIS'
  · apply Complex.ext
    · simpa only [Complex.re_sum, hRe, Complex.zero_re, Matrix.trace, Matrix.diag] using hRT'
    · simpa only [Complex.im_sum, hIm, Complex.zero_im, Matrix.trace, Matrix.diag] using hIT'
  · intro b
    apply Complex.ext
    · have h (a : Axis) : PR a b = PR b a := congrArg (fun A : Mat3 => A b a) hRS'
      simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hRe, zero_mul, sub_zero, Complex.zero_re, h, mul_comm, Matrix.mulVec, dotProduct,
        Pi.zero_apply] using congrFun hRN' b
    · have h (a : Axis) : PI a b = PI b a := congrArg (fun A : Mat3 => A b a) hIS'
      simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hIm, zero_mul, zero_add, Complex.zero_im, h, mul_comm, Matrix.mulVec, dotProduct,
        Pi.zero_apply] using congrFun hIN' b

private theorem norm_momentumDirection {k : Space3} (hk : k ≠ 0) :
    ‖‖k‖⁻¹ • k‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]

private theorem crossMatrix_entry_aemeasurable (a b : Axis) :
    AEMeasurable (fun k : Space3 => (crossMatrix (‖k‖⁻¹ • k) a b : ℂ)) volume := by
  have h : ContinuousOn (fun k : Space3 => (crossMatrix (‖k‖⁻¹ • k) a b : ℂ)) {0}ᶜ := by
    intro k hk
    have hDir : ContinuousAt (fun v : Space3 => ‖v‖⁻¹ • v) k :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (by simpa using hk))).smul
        continuousAt_id
    have hCoord (i : Axis) : ContinuousAt (fun v : Space3 => (‖v‖⁻¹ • v) i) k :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hDir
    apply (Complex.continuous_ofReal.continuousAt.comp _).continuousWithinAt
    fin_cases a <;> fin_cases b <;>
      first | exact continuousAt_const | exact hCoord _ | exact (hCoord _).neg
  have hm := h.aemeasurable (μ := (volume : Measure Space3)) (measurableSet_singleton _).compl
  rwa [restrict_compl_singleton] at hm

private theorem norm_crossMatrix_entry_le_one {k : Space3} (hk : k ≠ 0) (a b : Axis) :
    ‖(crossMatrix (‖k‖⁻¹ • k) a b : ℂ)‖ ≤ 1 := by
  let d := ‖k‖⁻¹ • k
  have hi (i : Axis) : ‖d i‖ ≤ 1 := (PiLp.norm_apply_le d i).trans (norm_momentumDirection hk).le
  rw [Complex.norm_real]
  change ‖crossMatrix d a b‖ ≤ 1
  fin_cases a <;> fin_cases b <;> norm_num [crossMatrix] <;>
    first | exact hi 0 | exact hi 1 | exact hi 2

/-- The transverse rotation preserves square-integrable amplitudes. -/
theorem rotateTensorAmplitude_amplitude {z : Amp} (hz : Amplitude z) :
    Amplitude (rotateTensorAmplitude z) := by
  constructor
  · rintro (⟨a,b⟩ | ⟨⟩)
    · change MemLp (fun k => ∑ i : Axis, (crossMatrix (‖k‖⁻¹ • k) a i : ℂ) * z k (tt i b)) 2 volume
      apply memLp_finsetSum
      intro i _
      apply (hz.1 (tt i b)).of_le_mul (c := 1)
        ((crossMatrix_entry_aemeasurable a i).mul (hz.1 (tt i b)).aemeasurable).aestronglyMeasurable
      filter_upwards [(volume : Measure Space3).ae_ne 0] with k hk
      change ‖(crossMatrix (‖k‖⁻¹ • k) a i : ℂ) * z k (tt i b)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_crossMatrix_entry_le_one hk a i) (norm_nonneg _)
    · exact MemLp.zero
  · filter_upwards [(volume : Measure Space3).ae_ne 0, hz.2] with k hk h
    exact rotate_screen hk h

private theorem amplitude_neg_column {z : Amp} (hz : Amplitude z) : Amplitude (-z) := by
  refine ⟨fun a => (hz.1 a).neg, hz.2.mono fun k hk => ?_⟩
  obtain ⟨hS,hT,hN⟩ := hk
  refine ⟨fun a b => congrArg Neg.neg (hS a b), ?_, fun b => ?_⟩
  · change ∑ a : Axis, -(z k (tt a a)) = 0
    rw [Finset.sum_neg_distrib, hT, neg_zero]
  · change ∑ a : Axis, (k a : ℂ) * -(z k (tt a b)) = 0
    simp only [mul_neg, Finset.sum_neg_distrib, hN, neg_zero]

end QG.Scalar.Laboratory
