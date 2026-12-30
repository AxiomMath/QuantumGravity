import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution
import Mathlib.Analysis.Analytic.Constructions

/-! Inverting the projected time block near flat data without losing a
cutoff-dependent factor. -/

noncomputable section
open QG.ScalarModel QG.Canonical
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

private abbrev CylinderOperator := CylinderL2 →L[ℂ] CylinderL2

/-- The perturbation of the projected time block, compressed on both sides. -/
def cylinderTimePerturbation (n : ℕ) : CylinderL1 →L[ℂ] CylinderOperator :=
  ((ContinuousLinearMap.compL ℂ CylinderL2 CylinderL2 CylinderL2 (cylinderCut n)).comp
    ((ContinuousLinearMap.compL ℂ CylinderL2 CylinderL2 CylinderL2).flip (cylinderCut n))).comp
    cylinderConvolution

/-- The time operator on the ambient space. On the cutoff range it is the
compression of the flat identity plus the variable coefficient. -/
def cylinderTimeBlock (n : ℕ) (f : CylinderL1) : CylinderOperator :=
  1 + cylinderTimePerturbation n f

@[simp]
theorem cylinderTimeBlock_apply (n : ℕ) (f : CylinderL1) (v : CylinderL2) :
    cylinderTimeBlock n f v = v + cylinderCut n (cylinderConvolution f (cylinderCut n v)) := rfl

private theorem cylinderCut_norm_apply (n : ℕ) (v : CylinderL2) : ‖cylinderCut n v‖ ≤ ‖v‖ :=
  ((cylinderCut n).le_opNorm v).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (cylinderCut_norm n) (norm_nonneg v))

theorem cylinderTimePerturbation_norm_le (n : ℕ) (f : CylinderL1) :
    ‖cylinderTimePerturbation n f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖cylinderCut n (cylinderConvolution f (cylinderCut n v))‖ ≤ _
  exact (cylinderCut_norm_apply _ _).trans (((cylinderConvolution f).le_opNorm _).trans
    (mul_le_mul (cylinderConvolution_norm_le f) (cylinderCut_norm_apply _ _) (norm_nonneg _) (norm_nonneg _)))

/-- The time coefficient in the energy receives only the L¹ cost of its
time derivative, uniformly over the Fourier cut. -/
theorem exists_hasDerivAt_cylinderTimeBlock (n : ℕ) (m : ℝ → CylinderL1)
    (t : ℝ) (m' : CylinderL1) (hm : HasDerivAt m m' t) :
    ∃ B : CylinderOperator, HasDerivAt (fun τ => cylinderTimeBlock n (m τ)) B t ∧ ‖B‖ ≤ ‖m'‖ := by
  let L := (cylinderTimePerturbation n).restrictScalars ℝ
  exact ⟨L m', (L.hasFDerivAt.comp_hasDerivAt t hm).const_add 1, cylinderTimePerturbation_norm_le n m'⟩

/-- The quadratic energy remains between one half and three halves of
the flat energy at every cutoff for a perturbation of norm at most one half. -/
theorem cylinderTimeBlock_energy_bounds (n : ℕ) (f : CylinderL1) (hf : ‖f‖ ≤ 1 / 2)
    (v : CylinderL2) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, cylinderTimeBlock n f v⟫_ℂ).re ∧
      (⟪v, cylinderTimeBlock n f v⟫_ℂ).re ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2 := by
  let B := cylinderTimePerturbation n f
  have hv : |(⟪v, B v⟫_ℂ).re| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have hb := (cylinderTimePerturbation_norm_le n f).trans hf
    calc
      _ ≤ ‖⟪v, B v⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖B v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * ((1 / 2 : ℝ) * ‖v‖) := mul_le_mul_of_nonneg_left
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have he : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  change _ ≤ (⟪v, v + B v⟫_ℂ).re ∧ (⟪v, v + B v⟫_ℂ).re ≤ _
  rw [inner_add_right, Complex.add_re, he]
  obtain ⟨hl, hh⟩ := abs_le.mp hv
  constructor <;> linarith

theorem cylinderTimeBlock_isUnit (n : ℕ) (f : CylinderL1) (hf : ‖f‖ < 1) :
    IsUnit (cylinderTimeBlock n f) := by
  have h : ‖-cylinderTimePerturbation n f‖ < 1 := by
    rw [norm_neg]
    exact (cylinderTimePerturbation_norm_le n f).trans_lt hf
  simpa only [sub_neg_eq_add, cylinderTimeBlock] using IsUnit.one_sub_of_norm_lt_one h

theorem analyticAt_cylinderTimeBlock_inverse (n : ℕ) (f : CylinderL1) (hf : ‖f‖ < 1) :
    AnalyticAt ℂ (fun g => Ring.inverse (cylinderTimeBlock n g)) f := by
  have h : AnalyticAt ℂ (cylinderTimeBlock n) f :=
    analyticAt_const.fun_add ((cylinderTimePerturbation n).analyticAt f)
  have hi : AnalyticAt ℂ Ring.inverse (cylinderTimeBlock n f) :=
    analyticOnNhd_inverse (𝕜 := ℂ) _ (cylinderTimeBlock_isUnit n f hf)
  exact hi.comp h

theorem cylinderTimeBlock_inner (n : ℕ) (f : CylinderL1)
    (hf : (fun p => f (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (f p))
    (v w : CylinderL2) :
    ⟪cylinderTimeBlock n f v, w⟫_ℂ = ⟪v, cylinderTimeBlock n f w⟫_ℂ := by
  simp only [cylinderTimeBlock_apply, inner_add_left, inner_add_right, cylinderCut_inner n
    (cylinderConvolution f (cylinderCut n v)) w, cylinderConvolution_inner f hf]
  rw [cylinderCut_inner]

theorem cylinderTimeBlock_norm_lower (n : ℕ) (f : CylinderL1) (v : CylinderL2) :
    (1 - ‖f‖) * ‖v‖ ≤ ‖cylinderTimeBlock n f v‖ := by
  let B := cylinderTimePerturbation n f
  have hp := (B.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (cylinderTimePerturbation_norm_le n f) (norm_nonneg v))
  have hm := norm_sub_le (v + B v) (B v)
  rw [add_sub_cancel_right] at hm
  change _ ≤ ‖v + B v‖
  rw [sub_mul, one_mul]
  linarith

theorem cylinderTimeBlock_inverse_norm (n : ℕ) (f : CylinderL1) (hf : ‖f‖ ≤ 1 / 2) :
    ‖Ring.inverse (cylinderTimeBlock n f)‖ ≤ 2 := by
  let B := cylinderTimeBlock n f
  have hB : IsUnit B := cylinderTimeBlock_isUnit n f (hf.trans_lt (by norm_num))
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have h := cylinderTimeBlock_norm_lower n f (Ring.inverse B v)
  have he : B (Ring.inverse B v) = v := congrArg (fun T : CylinderOperator => T v)
    (Ring.mul_inverse_cancel _ hB)
  change (1 - ‖f‖) * ‖Ring.inverse B v‖ ≤ ‖B (Ring.inverse B v)‖ at h
  rw [he] at h
  have hl := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - ‖f‖ by linarith)
    (norm_nonneg (Ring.inverse B v))
  linarith

/-- Inverting the near-flat mass on projected forcing gives a projected
velocity derivative and solves the compressed equation exactly. -/
theorem cylinderTimeBlock_inverse_projected (n : ℕ) (f : CylinderL1) (hf : ‖f‖ < 1)
    (g : CylinderL2) :
    let v := Ring.inverse (cylinderTimeBlock n f) (cylinderCut n g)
    cylinderCut n v = v ∧ cylinderTimeBlock n f v = cylinderCut n g := by
  let B := cylinderTimeBlock n f
  let P := cylinderCut n
  let v := Ring.inverse B (P g)
  have hB : IsUnit B := cylinderTimeBlock_isUnit n f hf
  have he : B v = P g := congrArg (fun T : CylinderOperator => T (P g)) (Ring.mul_inverse_cancel _ hB)
  have hBcomm (x : CylinderL2) : B (P x) = P (B x) := by
    simp only [B, P, cylinderTimeBlock_apply, map_add, cylinderCut_idem]
  have hInject : Function.Injective B := by
    have hLeft (x : CylinderL2) : Ring.inverse B (B x) = x :=
      congrArg (fun T : CylinderOperator => T x) (Ring.inverse_mul_cancel _ hB)
    exact Function.LeftInverse.injective hLeft
  change P v = v ∧ B v = P g
  refine ⟨hInject ?_, he⟩
  rw [hBcomm, he, show P (P g) = P g from cylinderCut_idem n g]

end QG.Scalar.Geometry.AuxiliaryPrice
