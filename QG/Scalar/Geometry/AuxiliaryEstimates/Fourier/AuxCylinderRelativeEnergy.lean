import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixTime
import QG.Scalar.Geometry.Flow.CutStability

/-! A signed cylindrical difference estimate with an additive
forcing error. Its constants involve only the differentiated matrix
entries and the unprojected L² forcing price. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem norm_mul_le_sum_cylinderSq {ι : Type*} [Fintype ι] (w : ι → CylinderL2)
    (a b : ι) : ‖w a‖ * ‖w b‖ ≤ ∑ j, ‖w j‖ ^ 2 := by
  have ha := Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hb := Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  nlinarith only [ha, hb, sq_nonneg (‖w a‖ - ‖w b‖)]

private theorem norm_sq_le_sum_cylinderSq {ι : Type*} [Fintype ι] (w : ι → CylinderL2) :
    ‖w‖ ^ 2 ≤ ∑ j, ‖w j‖ ^ 2 := by
  let S := ∑ j, ‖w j‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖w‖ ≤ Real.sqrt S := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).2 fun j =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hS)

/-- A forced difference equation in the symmetric compressed form gives
a two-sided L² comparison with no cutoff in the Grönwall coefficient.
The forcing may include the discrepancy of two Galerkin projections. -/
theorem cylinderMatrixTimeBlock_relative_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ℝ) (n : ℕ) (K : Axis → ι → ι → ℝ) (hK : ∀ i a b, K i a b = K i b a)
    (A dA : ℝ → Axis → ι → ι → CylinderL1) (B dB : ℝ → ι → ι → CylinderL1)
    (w v F : ℝ → ι → CylinderL2) {T C L R : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hNear : ∀ t ∈ Icc (-T) T, (∑ a, ∑ b, ‖B t a b‖) ≤ 1 / 2)
    (hB : ∀ t ∈ Icc (-T) T, ∀ a b, B t a b = B t b a)
    (hRealB : ∀ t ∈ Icc (-T) T, ∀ a b,
      (fun p => B t a b (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (B t a b p))
    (hA : ∀ t ∈ Icc (-T) T, ∀ i a b, A t i a b = A t i b a)
    (hRealA : ∀ t ∈ Icc (-T) T, ∀ i a b,
      (fun p => A t i a b (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (A t i a b p))
    (hdA : ∀ t ∈ Icc (-T) T, ∀ i a b, ⇑(dA t i a b) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (A t i a b))
    (hdB : ∀ t ∈ Icc (-T) T, ∀ a b, HasDerivAt (fun τ => B τ a b) (dB t a b) t)
    (hw : ∀ t ∈ Icc (-T) T, ∀ a, HasDerivAt (fun τ => w τ a) (v t a) t)
    (hflow : ∀ t ∈ Icc (-T) T, ∀ a, (∑ b, cylinderMatrixTimeBlock n (B t) a b (v t b)) =
      (∑ i, ∑ b, cylinderCut n (cylinderConvolution (A t i a b)
        (cylinderCutDerivative Q n i (cylinderCut n (w t b))))) +
      (∑ i, ∑ b, (K i a b : ℂ) • cylinderCutDerivative Q n i (w t b)) + F t a)
    (hcoeff : ∀ t ∈ Icc (-T) T,
      (∑ a, ∑ b, ‖dB t a b‖) + (∑ i, ∑ a, ∑ b, ‖dA t i a b‖) ≤ C)
    (hforce : ∀ t ∈ Icc (-T) T, (∑ a, ‖F t a‖ ^ 2) ≤ L * (∑ a, ‖w t a‖ ^ 2) + R)
    {t : ℝ} (ht : |t| ≤ T) :
    ‖w t‖ ^ 2 ≤ 2 * (((3 / 2 : ℝ) * ∑ a, ‖w 0 a‖ ^ 2) + R) *
      Real.exp ((1 + 2 * (C + L + 1)) * |t|) := by
  let M (τ : ℝ) := cylinderMatrixTimeBlock n (B τ)
  let M' (τ : ℝ) (a b : ι) := cylinderTimePerturbation n (dB τ a b)
  let E (τ : ℝ) := ∑ a, ∑ b, (⟪w τ a, M τ a b (w τ b)⟫_ℂ).re
  let S (τ : ℝ) := ∑ a, ‖w τ a‖ ^ 2
  have hS (τ : ℝ) : 0 ≤ S τ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE (τ : ℝ) (hτ : τ ∈ Icc (-T) T) :
      (1 / 2 : ℝ) * S τ ≤ E τ ∧ E τ ≤ (3 / 2 : ℝ) * S τ :=
    cylinderMatrixTimeBlock_energy_bounds n (B τ) (w τ) (hNear τ hτ)
  have hpos (τ : ℝ) (hτ : τ ∈ Icc (-T) T) : 0 ≤ E τ :=
    (mul_nonneg (by norm_num) (hS τ)).trans (hE τ hτ).1
  have hMd (τ : ℝ) (hτ : τ ∈ Icc (-T) T) (a b : ι) :
      HasDerivAt (fun ρ => M ρ a b) (M' τ a b) τ :=
    hasDerivAt_cylinderMatrixTimeBlock n B a b τ _ (hdB τ hτ a b)
  have hMsym (τ : ℝ) (hτ : τ ∈ Icc (-T) T) (a b : ι) (x y : CylinderL2) :
      ⟪M τ a b x, y⟫_ℂ = ⟪x, M τ b a y⟫_ℂ :=
    cylinderMatrixTimeBlock_symm n (B τ) (hB τ hτ) (hRealB τ hτ) a b x y
  have hdiff (τ : ℝ) (hτ : τ ∈ Icc (-T) T) : HasDerivAt E (deriv E τ) τ :=
    (hasDerivAt_cylinder_matrix_energy M (M' τ) w τ (v τ) (hMd τ hτ) (hw τ hτ)
      (hMsym τ hτ)).differentiableAt.hasDerivAt
  have hK' : 0 ≤ (2 : ℝ) * (C + L + 1) := by positivity
  have hrate (τ : ℝ) (hτ : τ ∈ Icc (-T) T) :
      |deriv E τ| ≤ 2 * (C + L + 1) * E τ + R := by
    have hraw := abs_deriv_cylinder_matrix_energy_le Q n K hK (A τ) (dA τ) (hA τ hτ) (hdA τ hτ)
      (fun i a b => cylinderConvolution_inner (A τ i a b) (hRealA τ hτ i a b))
      M (M' τ) w τ (v τ) (F τ) (hMd τ hτ) (hw τ hτ) (hMsym τ hτ) (hflow τ hτ)
    have htime :
        (∑ a, ∑ b, ‖M' τ a b‖ * (‖w τ a‖ * ‖w τ b‖)) ≤ (∑ a, ∑ b, ‖dB τ a b‖) * S τ := by
      simp only [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul (cylinderTimePerturbation_norm_le n (dB τ a b))
          (norm_mul_le_sum_cylinderSq (w τ) a b) (by positivity) (norm_nonneg _)
    have hspace :
        (∑ i, ∑ a, ∑ b, ‖dA τ i a b‖ * (‖w τ a‖ * ‖w τ b‖)) ≤
          (∑ i, ∑ a, ∑ b, ‖dA τ i a b‖) * S τ := by
      simp only [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (norm_mul_le_sum_cylinderSq (w τ) a b) (norm_nonneg _)
    have hf : 2 * (∑ a, ‖w τ a‖ * ‖F τ a‖) ≤ (L + 1) * S τ + R := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ a, (‖w τ a‖ ^ 2 + ‖F τ a‖ ^ 2) := by
          apply Finset.sum_le_sum
          intro a _
          nlinarith only [sq_nonneg (‖w τ a‖ - ‖F τ a‖)]
        _ = S τ + ∑ a, ‖F τ a‖ ^ 2 := Finset.sum_add_distrib
        _ ≤ S τ + (L * S τ + R) := add_le_add le_rfl (hforce τ hτ)
        _ = _ := by ring
    have hsE : S τ ≤ 2 * E τ := by linarith only [(hE τ hτ).1]
    calc
      _ ≤ _ := hraw
      _ ≤ (∑ a, ∑ b, ‖dB τ a b‖) * S τ +
          (∑ i, ∑ a, ∑ b, ‖dA τ i a b‖) * S τ + ((L + 1) * S τ + R) :=
        add_le_add (add_le_add htime hspace) hf
      _ ≤ C * S τ + ((L + 1) * S τ + R) := by
        rw [← add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hcoeff τ hτ) (hS τ)) le_rfl
      _ = (C + L + 1) * S τ + R := by ring
      _ ≤ _ := by
        rw [mul_comm (2 : ℝ), mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hsE (by positivity)) le_rfl
  have hgr := QG.Scalar.Geometry.Dirichlet.gronwall_with_error_two_sided hK' hR hpos hdiff hrate ht
  have h0 : (0 : ℝ) ∈ Icc (-T) T :=
    ⟨neg_nonpos.mpr ((abs_nonneg t).trans ht), (abs_nonneg t).trans ht⟩
  have hut : ‖w t‖ ^ 2 ≤ 2 * E t := by
    apply (norm_sq_le_sum_cylinderSq (w t)).trans
    change S t ≤ _
    linarith only [(hE t (abs_le.mp ht)).1]
  apply hut.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact hgr.trans (mul_le_mul_of_nonneg_right (add_le_add (hE 0 h0).2 le_rfl) (Real.exp_nonneg _))

end QG.Scalar.Geometry.AuxiliaryPrice
