import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock

/-! Coercivity and time differentiation for the compressed matrix of
cylindrical multiplication operators. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The flat rate identity and the two-sided cutoff on the variable part
of each entry of the time matrix. -/
def cylinderMatrixTimeBlock {ι : Type*} [DecidableEq ι]
    (n : ℕ) (f : ι → ι → CylinderL1) (a b : ι) : CylinderL2 →L[ℂ] CylinderL2 :=
  (if a = b then 1 else 0) + cylinderTimePerturbation n (f a b)

theorem hasDerivAt_cylinderMatrixTimeBlock {ι : Type*} [DecidableEq ι]
    (n : ℕ) (f : ℝ → ι → ι → CylinderL1) (a b : ι) (t : ℝ) (f' : CylinderL1)
    (hf : HasDerivAt (fun τ => f τ a b) f' t) :
    HasDerivAt (fun τ => cylinderMatrixTimeBlock n (f τ) a b) (cylinderTimePerturbation n f') t :=
  (((cylinderTimePerturbation n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf).const_add _

theorem cylinderMatrixTimeBlock_symm {ι : Type*} [DecidableEq ι]
    (n : ℕ) (f : ι → ι → CylinderL1) (hf : ∀ a b, f a b = f b a)
    (hreal : ∀ a b, (fun p => f a b (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (f a b p))
    (a b : ι) (x y : CylinderL2) :
    ⟪cylinderMatrixTimeBlock n f a b x, y⟫_ℂ = ⟪x, cylinderMatrixTimeBlock n f b a y⟫_ℂ := by
  have hA : ⟪cylinderTimePerturbation n (f a b) x, y⟫_ℂ =
      ⟪x, cylinderTimePerturbation n (f b a) y⟫_ℂ := by
    have h := cylinderTimeBlock_inner n (f a b) (hreal a b) x y
    simp only [cylinderTimeBlock_apply, inner_add_left, inner_add_right, add_right_inj] at h
    rw [← hf a b]
    exact h
  simp only [cylinderMatrixTimeBlock, add_apply, inner_add_left, inner_add_right, hA]
  by_cases hab : a = b <;> simp [hab, eq_comm (a := b)]

/-- The sum of the L¹ norms of the time-matrix perturbations controls
the deviation from the flat cylindrical quadratic energy. -/
theorem cylinderMatrixTimeBlock_energy_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (f : ι → ι → CylinderL1) (u : ι → CylinderL2)
    (hf : (∑ a, ∑ b, ‖f a b‖) ≤ 1 / 2) :
    (1 / 2 : ℝ) * (∑ a, ‖u a‖ ^ 2) ≤ (∑ a, ∑ b, (⟪u a, cylinderMatrixTimeBlock n f a b (u b)⟫_ℂ).re) ∧
      (∑ a, ∑ b, (⟪u a, cylinderMatrixTimeBlock n f a b (u b)⟫_ℂ).re) ≤ (3 / 2 : ℝ) * (∑ a, ‖u a‖ ^ 2) := by
  let E := ∑ a, ‖u a‖ ^ 2
  let X (a b : ι) := (⟪u a, cylinderTimePerturbation n (f a b) (u b)⟫_ℂ).re
  have hdiag (a b : ι) :
      (⟪u a, (if a = b then (1 : CylinderL2 →L[ℂ] CylinderL2) else 0) (u b)⟫_ℂ).re =
        if a = b then ‖u a‖ ^ 2 else 0 := by
    by_cases hab : a = b
    · subst b
      simp only [↓reduceIte, one_apply_eq_self]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    · simp [hab]
  have henergy : (∑ a, ∑ b, (⟪u a, cylinderMatrixTimeBlock n f a b (u b)⟫_ℂ).re) =
      E + ∑ a, ∑ b, X a b := by
    simp only [cylinderMatrixTimeBlock, add_apply, inner_add_right, Complex.add_re,
      Finset.sum_add_distrib, hdiag, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, E, X]
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfactor (a b : ι) : ‖u a‖ * ‖u b‖ ≤ E := by
    have ha : ‖u a‖ ^ 2 ≤ E := Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have hb : ‖u b‖ ^ 2 ≤ E := Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    nlinarith [sq_nonneg (‖u a‖ - ‖u b‖)]
  have hcost (a b : ι) : |X a b| ≤ ‖f a b‖ * E := by
    let T := cylinderTimePerturbation n (f a b)
    calc
      _ ≤ ‖⟪u a, T (u b)⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u a‖ * ‖T (u b)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u a‖ * (‖f a b‖ * ‖u b‖) := mul_le_mul_of_nonneg_left
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (cylinderTimePerturbation_norm_le n (f a b)) (norm_nonneg _))) (norm_nonneg _)
      _ = ‖f a b‖ * (‖u a‖ * ‖u b‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfactor a b) (norm_nonneg _)
  have hdev : |∑ a, ∑ b, X a b| ≤ (1 / 2 : ℝ) * E := by
    calc
      _ ≤ ∑ a, ∑ b, ‖f a b‖ * E := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun b _ => hcost a b))
      _ = (∑ a, ∑ b, ‖f a b‖) * E := by simp only [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hf hE
  rw [henergy]
  obtain ⟨hl, hh⟩ := abs_le.mp hdev
  constructor <;> linarith

end QG.Scalar.Geometry.AuxiliaryPrice
