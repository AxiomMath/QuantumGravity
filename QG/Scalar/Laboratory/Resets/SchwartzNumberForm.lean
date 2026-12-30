import QG.Scalar.Laboratory.Resets.ResetNumber

/-! First number form on the ordinary coordinate Schwartz core. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace LineDeriv

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Spectral Recognition
open private coordinateId coordL2 radiusAction numberAction numberAction_graph from QG.Scalar.Laboratory.Resets.ResetNumber
open private coordinateCLM coordinate_hasTemperateGrowth schwartz_inner_eq_integral
  from QG.Oscillator.Schwartz

variable {n : ℕ}

private abbrev dir (i : Fin n) : Coord n := EuclideanSpace.single i 1
private abbrev Q (i : Fin n) := schwartzCanonical 1 (.inl i)
private abbrev D (i : Fin n) (f : SchwartzMap (Coord n) ℂ) := ∂_{dir i} f
private abbrev P (i : Fin n) := schwartzCanonical 1 (.inr i)

private def schwartzLower (i : Fin n) (f : SchwartzMap (Coord n) ℂ) := Q i f + D i f
private def raise (i : Fin n) (f : SchwartzMap (Coord n) ℂ) := Q i f - D i f

private theorem Q_apply (i : Fin n) (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    Q i f x = (x i : ℂ) * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (coordinate_hasTemperateGrowth i) _ _

private theorem DQ (i : Fin n) (f : SchwartzMap (Coord n) ℂ) :
    D i (Q i f) = Q i (D i f) + f := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, Q_apply, add_apply]
  rw [show (Q i f : Coord n → ℂ) = coordinateCLM i * (f : Coord n → ℂ) by
    funext y
    exact Q_apply i f y]
  rw [fderiv_mul (coordinateCLM i).differentiableAt (f.differentiable x)]
  simp only [ContinuousLinearMap.fderiv, add_apply,
    smul_apply, smul_eq_mul]
  have h (y : Coord n) : coordinateCLM i y = (y i : ℂ) := rfl
  simp [h, dir, EuclideanSpace.single]

private theorem raise_lower (i : Fin n) (f : SchwartzMap (Coord n) ℂ) :
    raise i (schwartzLower i f) = Q i (Q i f) + P i (P i f) - f := by
  have hP (g : SchwartzMap (Coord n) ℂ) : P i g = -Complex.I • D i g := by
    simp [schwartzCanonical]
  unfold raise schwartzLower
  have hQ (g h : SchwartzMap (Coord n) ℂ) : Q i (g + h) = Q i g + Q i h :=
    (SchwartzMap.smulLeftCLM ℂ _).map_add _ _
  rw [hQ]
  simp only [hP, LineDeriv.lineDerivOp_add, DQ, LineDeriv.lineDerivOp_smul, smul_smul,
    neg_mul, mul_neg, neg_neg]
  rw [← pow_two, Complex.I_sq, neg_one_smul]
  abel

private theorem numberAction_factor (f : SchwartzMap (Coord n) ℂ) :
    numberAction f = (2 : ℂ)⁻¹ • ∑ i, raise i (schwartzLower i f) := by
  simp only [raise_lower, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, numberAction, radiusAction]
  congr 2
  exact Nat.cast_smul_eq_nsmul ℂ n f

private theorem D_antisymm (i : Fin n) (f g : SchwartzMap (Coord n) ℂ) :
    ⟪coordL2 (D i f), coordL2 g⟫_ℂ = -⟪coordL2 f, coordL2 (D i g)⟫_ℂ := by
  simp only [coordL2, schwartz_inner_eq_integral, RCLike.inner_apply']
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have h := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f g L (dir i)
  change (∫ x, conj (f x) * D i g x) = -∫ x, conj (D i f x) * g x at h
  rw [h, neg_neg]

private theorem raise_adjoint (i : Fin n) (f g : SchwartzMap (Coord n) ℂ) :
    ⟪coordL2 f, coordL2 (raise i g)⟫_ℂ = ⟪coordL2 (schwartzLower i f), coordL2 g⟫_ℂ := by
  let L := SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume
  change ⟪L f, L (Q i g - D i g)⟫_ℂ = ⟪L (Q i f + D i f), L g⟫_ℂ
  rw [map_sub, map_add, inner_sub_right, inner_add_left]
  change ⟪coordL2 f, coordL2 (Q i g)⟫_ℂ - ⟪coordL2 f, coordL2 (D i g)⟫_ℂ =
    ⟪coordL2 (Q i f), coordL2 g⟫_ℂ + ⟪coordL2 (D i f), coordL2 g⟫_ℂ
  rw [schwartzCanonical_symmetric 1 (.inl i) f g, D_antisymm, sub_eq_add_neg]

private theorem numberAction_form (f : SchwartzMap (Coord n) ℂ) :
    Complex.re ⟪coordL2 f, coordL2 (numberAction f)⟫_ℂ =
      (1 / 2 : ℝ) * ∑ i, ‖coordL2 (schwartzLower i f)‖ ^ 2 := by
  rw [numberAction_factor]
  let L := SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume
  change Complex.re ⟪L f, L ((2 : ℂ)⁻¹ • ∑ i, raise i (schwartzLower i f))⟫_ℂ = _
  rw [map_smul, map_sum, inner_smul_right, inner_sum]
  change Complex.re ((2 : ℂ)⁻¹ * ∑ i, ⟪coordL2 f, coordL2 (raise i (schwartzLower i f))⟫_ℂ) = _
  simp_rw [raise_adjoint, inner_self_eq_norm_sq_to_K]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.mul_re]
  simp [one_div, ← Complex.ofReal_pow]

end QG.Scalar.Laboratory
