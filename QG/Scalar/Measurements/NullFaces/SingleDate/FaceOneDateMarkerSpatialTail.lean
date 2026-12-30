import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! From Cartesian momentum derivatives to the simultaneous exterior
bound on the correlated three-leg column. -/

noncomputable section

open MeasureTheory Set Filter InnerProductSpace SchwartzMap LineDeriv
open scoped SchwartzMap FourierTransform InnerProductSpace Classical

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def markerDerivative (u : E) (j : ℕ) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  (lineDerivOp u)^[j] f

private theorem inverseFourier_markerDerivative (u : E) (j : ℕ)
    (f : 𝓢(E, ℂ)) (x : E) :
    𝓕⁻ (markerDerivative u j f) x =
      (-(2 * Real.pi * Complex.I) * (⟪x, u⟫_ℝ : ℂ)) ^ j * 𝓕⁻ f x := by
  have ht : Function.HasTemperateGrowth (fun x : E => ⟪x, u⟫_ℝ) :=
    ((innerSL ℝ).flip u).hasTemperateGrowth
  induction j with
  | zero => simp [markerDerivative]
  | succ j ih =>
    rw [show markerDerivative u (j + 1) f = lineDerivOp u (markerDerivative u j f) by
      simp only [markerDerivative, Function.iterate_succ_apply'], SchwartzMap.fourierInv_lineDerivOp_eq,
      smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, Complex.real_smul, smul_eq_mul,
      ih, pow_succ']
    ring

private theorem markerDerivative_weight (u : E) (j : ℕ) (f : 𝓢(E, ℂ)) (x : E) :
    ‖𝓕⁻ (markerDerivative u j f) x‖ ^ 2 =
      (2 * Real.pi * |⟪x, u⟫_ℝ|) ^ (2 * j) * ‖𝓕⁻ f x‖ ^ 2 := by
  rw [inverseFourier_markerDerivative, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
  congr 3
  rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- The exterior can select a different Cartesian direction on each
configuration. The finite sum pays for every direction, with the L² norm
taken on the full joint Euclidean position space. -/
theorem oneDateMarkerSpatialTail {ι : Type*} [Fintype ι] (u : ι → E)
    (f : 𝓢(E, ℂ)) {b : ℝ} (hb : 0 < b) (j : ℕ) :
    (2 * Real.pi * b) ^ (2 * j) *
      (∫ x in {x | ∃ i, b ≤ |⟪x, u i⟫_ℝ|}, ‖𝓕⁻ f x‖ ^ 2) ≤
        ∑ i, ∫ x, ‖markerDerivative (u i) j f x‖ ^ 2 := by
  let S := {x : E | ∃ i, b ≤ |⟪x, u i⟫_ℝ|}
  have hS : MeasurableSet S := by
    rw [show S = ⋃ i, {x : E | b ≤ |⟪x, u i⟫_ℝ|} by ext x; simp [S]]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const
      (((innerSL ℝ).flip (u i)).continuous.abs.measurable)
  have hI (g : 𝓢(E, ℂ)) : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq g.continuous.aestronglyMeasurable.norm).mp (g.memLp 2).norm
  have hPl (g : 𝓢(E, ℂ)) : (∫ x, ‖𝓕⁻ g x‖ ^ 2) = ∫ x, ‖g x‖ ^ 2 := by
    have h := SchwartzMap.integral_norm_sq_fourier (𝓕⁻ g)
    simpa only [FourierTransform.fourier_fourierInv_eq] using h.symm
  have hPoint (x : E) :
      S.indicator (fun x => (2 * Real.pi * b) ^ (2 * j) * ‖𝓕⁻ f x‖ ^ 2) x ≤
        ∑ i, ‖𝓕⁻ (markerDerivative (u i) j f) x‖ ^ 2 := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      obtain ⟨i, hi⟩ := hx
      exact ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi (by positivity)) _)
        (sq_nonneg ‖𝓕⁻ f x‖)).trans_eq (markerDerivative_weight (u i) j f x).symm).trans
          (Finset.single_le_sum (f := fun k => ‖𝓕⁻ (markerDerivative (u k) j f) x‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := integral_mono ((hI (𝓕⁻ f)).const_mul _ |>.indicator hS)
    (integrable_finsetSum _ fun i _ => hI (𝓕⁻ (markerDerivative (u i) j f))) hPoint
  rw [integral_indicator hS, integral_const_mul, integral_finsetSum _
    (fun i _ => hI (𝓕⁻ (markerDerivative (u i) j f)))] at h
  simpa only [hPl] using h

end QG.Scalar.Laboratory
