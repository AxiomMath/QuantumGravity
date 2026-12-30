import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeEnergy

/-! The commutator estimate for a finite symmetric matrix of cylindrical
convolution operators. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem cylinderConvolution_pair_energy (Q : ℝ) (n : ℕ) (i : Axis)
    (f df : CylinderL1) (hdf : ⇑df =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i f)
    (hA : ∀ v w, ⟪cylinderConvolution f v, w⟫_ℂ = ⟪v, cylinderConvolution f w⟫_ℂ)
    (x y : CylinderL2) :
    let P := cylinderCut n
    let D := cylinderCutDerivative Q n i
    let A := cylinderConvolution f
    |(⟪x, P (A (D (P y)))⟫_ℂ).re + (⟪y, P (A (D (P x)))⟫_ℂ).re| ≤
      ‖cylinderConvolution df‖ * (‖x‖ * ‖y‖) := by
  let P := cylinderCut n
  let D := cylinderCutDerivative Q n i
  let A := cylinderConvolution f
  let A' := cylinderConvolution df
  have hswap : (⟪y, P (A (D (P x)))⟫_ℂ).re = -(⟪x, P (D (A (P y)))⟫_ℂ).re := by
    calc
      _ = (⟪P y, A (D (P x))⟫_ℂ).re :=
        congrArg Complex.re (cylinderCut_inner n y (A (D (P x)))).symm
      _ = (⟪A (P y), D (P x)⟫_ℂ).re :=
        congrArg Complex.re (hA (P y) (D (P x))).symm
      _ = (⟪D (P x), A (P y)⟫_ℂ).re :=
        inner_re_symm (𝕜 := ℂ) (A (P y)) (D (P x))
      _ = -(⟪P x, D (A (P y))⟫_ℂ).re := by rw [cylinderCutDerivative_skew, Complex.neg_re]
      _ = _ := congrArg (fun z : ℂ => -z.re) (cylinderCut_inner n x (D (A (P y))))
  have hcomm : P (A (D (P y)) - D (A (P y))) = -P (A' (P y)) :=
    cylinderCut_convolution_commutator Q n i f df hdf y
  have hp (v : CylinderL2) : ‖P v‖ ≤ ‖v‖ := (P.le_opNorm v).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (cylinderCut_norm n) (norm_nonneg v))
  change |(⟪x, P (A (D (P y)))⟫_ℂ).re + (⟪y, P (A (D (P x)))⟫_ℂ).re| ≤ _
  rw [hswap, ← sub_eq_add_neg, ← Complex.sub_re, ← inner_sub_right, ← map_sub, hcomm,
    inner_neg_right, Complex.neg_re, abs_neg]
  calc
    _ ≤ ‖⟪x, P (A' (P y))⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖P (A' (P y))‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A'‖ * ‖y‖) := mul_le_mul_of_nonneg_left
      ((hp _).trans ((A'.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _))))
      (norm_nonneg _)
    _ = _ := by ring

/-- The real principal energy of a symmetric coefficient matrix is controlled
by convolution operator norms of its differentiated entries, uniformly
in the Fourier cutoff. -/
theorem cylinderConvolution_matrix_principal_energy_opNorm {ι : Type*} [Fintype ι]
    (Q : ℝ) (n : ℕ) (i : Axis) (f df : ι → ι → CylinderL1)
    (hf : ∀ a b, f a b = f b a)
    (hdf : ∀ a b, ⇑(df a b) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (f a b))
    (hA : ∀ a b v w, ⟪cylinderConvolution (f a b) v, w⟫_ℂ =
      ⟪v, cylinderConvolution (f a b) w⟫_ℂ)
    (u : ι → CylinderL2) :
    let P := cylinderCut n
    let D := cylinderCutDerivative Q n i
    |2 * (∑ a, ∑ b, (⟪u a, P (cylinderConvolution (f a b) (D (P (u b))))⟫_ℂ).re)| ≤
      ∑ a, ∑ b, ‖cylinderConvolution (df a b)‖ * (‖u a‖ * ‖u b‖) := by
  let P := cylinderCut n
  let D := cylinderCutDerivative Q n i
  let X (a b : ι) := (⟪u a, P (cylinderConvolution (f a b) (D (P (u b))))⟫_ℂ).re
  have hprob (a b : ι) : |X a b + X b a| ≤ ‖cylinderConvolution (df a b)‖ * (‖u a‖ * ‖u b‖) := by
    have he := cylinderConvolution_pair_energy Q n i (f a b) (df a b) (hdf a b) (hA a b) (u a) (u b)
    change |X a b + (⟪u b, P (cylinderConvolution (f a b) (D (P (u a))))⟫_ℂ).re| ≤ _ at he
    simpa only [hf a b] using he
  have hsum : 2 * (∑ a, ∑ b, X a b) = ∑ a, ∑ b, (X a b + X b a) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => X b a), two_mul]
  change |2 * (∑ a, ∑ b, X a b)| ≤ _
  rw [hsum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hprob a b))

/-- The real principal energy of a symmetric coefficient matrix is controlled
by the cylindrical L¹ norms of its differentiated entries, uniformly in the
Fourier cutoff. -/
theorem cylinderConvolution_matrix_principal_energy {ι : Type*} [Fintype ι]
    (Q : ℝ) (n : ℕ) (i : Axis) (f df : ι → ι → CylinderL1)
    (hf : ∀ a b, f a b = f b a)
    (hdf : ∀ a b, ⇑(df a b) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (f a b))
    (hA : ∀ a b v w, ⟪cylinderConvolution (f a b) v, w⟫_ℂ =
      ⟪v, cylinderConvolution (f a b) w⟫_ℂ)
    (u : ι → CylinderL2) :
    let P := cylinderCut n
    let D := cylinderCutDerivative Q n i
    |2 * (∑ a, ∑ b, (⟪u a, P (cylinderConvolution (f a b) (D (P (u b))))⟫_ℂ).re)| ≤
      ∑ a, ∑ b, ‖df a b‖ * (‖u a‖ * ‖u b‖) := by
  refine (cylinderConvolution_matrix_principal_energy_opNorm Q n i f df hf hdf hA u).trans ?_
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (cylinderConvolution_norm_le _) (by positivity)

/-- The constant real symmetric principal matrix contributes exactly zero
to the cylindrical energy, including its modulated derivative. -/
theorem cylinderFlat_matrix_principal_energy_zero {ι : Type*} [Fintype ι]
    (Q : ℝ) (n : ℕ) (i : Axis) (K : ι → ι → ℝ) (hK : ∀ a b, K a b = K b a)
    (u : ι → CylinderL2) :
    (∑ a, ∑ b, (⟪u a, (K a b : ℂ) • cylinderCutDerivative Q n i (u b)⟫_ℂ).re) = 0 := by
  let D := cylinderCutDerivative Q n i
  let X (a b : ι) := (⟪u a, (K a b : ℂ) • D (u b)⟫_ℂ).re
  have hX (a b : ι) : X b a = -X a b := by
    have h : (⟪u b, D (u a)⟫_ℂ).re = -(⟪u a, D (u b)⟫_ℂ).re := by
      calc
        _ = (⟪D (u a), u b⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) (u b) (D (u a))
        _ = _ := by rw [cylinderCutDerivative_skew, Complex.neg_re]
    change (⟪u b, (K b a : ℂ) • D (u a)⟫_ℂ).re = -(⟪u a, (K a b : ℂ) • D (u b)⟫_ℂ).re
    rw [inner_smul_right, inner_smul_right, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hK b a, h,
      mul_neg]
  have hz : (∑ a, ∑ b, X a b) = -(∑ a, ∑ b, X a b) := by
    calc
      _ = ∑ a, ∑ b, X b a := Finset.sum_comm
      _ = ∑ a, ∑ b, -X a b := Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => hX a b
      _ = _ := by simp only [Finset.sum_neg_distrib]
  change (∑ a, ∑ b, X a b) = 0
  linarith

/-- The cylindrical quadratic matrix energy has a coefficient derivative
term and the symmetrized contribution from the rate equation. -/
theorem hasDerivAt_cylinder_matrix_energy {ι : Type*} [Fintype ι]
    (M : ℝ → ι → ι → CylinderL2 →L[ℂ] CylinderL2)
    (M' : ι → ι → CylinderL2 →L[ℂ] CylinderL2)
    (u : ℝ → ι → CylinderL2) (t : ℝ) (v : ι → CylinderL2)
    (hM : ∀ a b, HasDerivAt (fun τ => M τ a b) (M' a b) t)
    (hu : ∀ a, HasDerivAt (fun τ => u τ a) (v a) t)
    (hsymm : ∀ a b x y, ⟪M t a b x, y⟫_ℂ = ⟪x, M t b a y⟫_ℂ) :
    HasDerivAt (fun τ => ∑ a, ∑ b, (⟪u τ a, M τ a b (u τ b)⟫_ℂ).re)
      ((∑ a, ∑ b, (⟪u t a, M' a b (u t b)⟫_ℂ).re) +
        2 * (∑ a, ∑ b, (⟪u t a, M t a b (v b)⟫_ℂ).re)) t := by
  let : InnerProductSpace ℝ CylinderL2 := InnerProductSpace.complexToReal
  let R := ContinuousLinearMap.restrictScalarsL ℂ CylinderL2 CylinderL2 ℝ ℝ
  let A (a b : ι) := (⟪u t a, M' a b (u t b)⟫_ℂ).re
  let B (a b : ι) := (⟪u t a, M t a b (v b)⟫_ℂ).re
  have hterm (a b : ι) :
      HasDerivAt (fun τ => (⟪u τ a, M τ a b (u τ b)⟫_ℂ).re) (A a b + B a b + B b a) t := by
    have hreal : HasDerivAt (fun τ => (M τ a b).restrictScalars ℝ) ((M' a b).restrictScalars ℝ) t :=
      R.hasFDerivAt.comp_hasDerivAt t (hM a b)
    have hv : HasDerivAt (fun τ => M τ a b (u τ b)) (M' a b (u t b) + M t a b (v b)) t :=
      hreal.clm_apply (hu b)
    refine ((hu a).inner ℝ hv).congr_deriv ?_
    change (⟪u t a, M' a b (u t b) + M t a b (v b)⟫_ℂ).re + (⟪v a, M t a b (u t b)⟫_ℂ).re = _
    have hcross : (⟪v a, M t a b (u t b)⟫_ℂ).re = B b a :=
      (inner_re_symm (𝕜 := ℂ) (v a) (M t a b (u t b))).trans
        (congrArg Complex.re (hsymm a b (u t b) (v a)))
    rw [inner_add_right, Complex.add_re, hcross]
  refine (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => hterm a b).congr_deriv ?_
  change (∑ a, ∑ b, (A a b + B a b + B b a)) = (∑ a, ∑ b, A a b) + 2 * (∑ a, ∑ b, B a b)
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => B b a), two_mul, add_assoc]

private theorem cylinder_inner_re_sum {κ : Type*} [Fintype κ] (x : CylinderL2)
    (F : κ → CylinderL2) :
    (⟪x, ∑ k, F k⟫_ℂ).re = ∑ k, (⟪x, F k⟫_ℂ).re :=
  (congrArg Complex.re (inner_sum Finset.univ F x)).trans (map_sum Complex.reCLM _ _)

/-- For a symmetric cylindrical matrix system the signed energy rate is
controlled by the differentiated coefficient operators and the forcing. -/
theorem abs_deriv_cylinder_matrix_energy_le_opNorm {ι : Type*} [Fintype ι]
    (Q : ℝ) (n : ℕ) (K : Axis → ι → ι → ℝ) (hK : ∀ i a b, K i a b = K i b a)
    (A dA : Axis → ι → ι → CylinderL1)
    (hA : ∀ i a b, A i a b = A i b a)
    (hdA : ∀ i a b, ⇑(dA i a b) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (A i a b))
    (hreal : ∀ i a b p q, ⟪cylinderConvolution (A i a b) p, q⟫_ℂ =
      ⟪p, cylinderConvolution (A i a b) q⟫_ℂ)
    (M : ℝ → ι → ι → CylinderL2 →L[ℂ] CylinderL2)
    (M' : ι → ι → CylinderL2 →L[ℂ] CylinderL2)
    (u : ℝ → ι → CylinderL2) (t : ℝ) (v f : ι → CylinderL2)
    (hM : ∀ a b, HasDerivAt (fun τ => M τ a b) (M' a b) t)
    (hu : ∀ a, HasDerivAt (fun τ => u τ a) (v a) t)
    (hsymm : ∀ a b x y, ⟪M t a b x, y⟫_ℂ = ⟪x, M t b a y⟫_ℂ)
    (hflow : ∀ a, (∑ b, M t a b (v b)) =
      (∑ i, ∑ b, cylinderCut n (cylinderConvolution (A i a b)
        (cylinderCutDerivative Q n i (cylinderCut n (u t b))))) +
      (∑ i, ∑ b, (K i a b : ℂ) • cylinderCutDerivative Q n i (u t b)) + f a) :
    |deriv (fun τ => ∑ a, ∑ b, (⟪u τ a, M τ a b (u τ b)⟫_ℂ).re) t| ≤
      (∑ a, ∑ b, ‖M' a b‖ * (‖u t a‖ * ‖u t b‖)) +
        (∑ i, ∑ a, ∑ b, ‖cylinderConvolution (dA i a b)‖ * (‖u t a‖ * ‖u t b‖)) +
        2 * (∑ a, ‖u t a‖ * ‖f a‖) := by
  let w := u t
  let Z (i : Axis) (a b : ι) := cylinderCut n (cylinderConvolution (A i a b)
    (cylinderCutDerivative Q n i (cylinderCut n (w b))))
  let T (i : Axis) (a b : ι) := (K i a b : ℂ) • cylinderCutDerivative Q n i (w b)
  let L (a b : ι) := (⟪w a, M' a b (w b)⟫_ℂ).re
  let N (i : Axis) (a b : ι) := (⟪w a, Z i a b⟫_ℂ).re
  let C (i : Axis) (a b : ι) := (⟪w a, T i a b⟫_ℂ).re
  let E (a : ι) := (⟪w a, f a⟫_ℂ).re
  have he (a : ι) : (∑ b, (⟪w a, M t a b (v b)⟫_ℂ).re) =
      (∑ i, ∑ b, N i a b) + (∑ i, ∑ b, C i a b) + E a := by
    rw [← cylinder_inner_re_sum (w a) (fun b => M t a b (v b)), hflow a]
    change (⟪w a, (∑ i, ∑ b, Z i a b) + (∑ i, ∑ b, T i a b) + f a⟫_ℂ).re = _
    simp only [inner_add_right, Complex.add_re, cylinder_inner_re_sum, N, C, E]
  have hflat : (∑ i, ∑ a, ∑ b, C i a b) = 0 :=
    Finset.sum_eq_zero fun i _ => cylinderFlat_matrix_principal_energy_zero Q n i (K i) (hK i) w
  have heq : (∑ a, ∑ b, (⟪w a, M t a b (v b)⟫_ℂ).re) =
      (∑ i, ∑ a, ∑ b, N i a b) + ∑ a, E a := by
    simp only [he, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a i => ∑ b, N i a b),
      Finset.sum_comm (f := fun a i => ∑ b, C i a b), hflat, add_zero]
  have hL (a b : ι) : |L a b| ≤ ‖M' a b‖ * (‖w a‖ * ‖w b‖) := by
    calc
      _ ≤ ‖⟪w a, M' a b (w b)⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖w a‖ * ‖M' a b (w b)‖ := norm_inner_le_norm _ _
      _ ≤ ‖w a‖ * (‖M' a b‖ * ‖w b‖) :=
        mul_le_mul_of_nonneg_left ((M' a b).le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hE : |∑ a, E a| ≤ ∑ a, ‖w a‖ * ‖f a‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have hN : |2 * (∑ i, ∑ a, ∑ b, N i a b)| ≤ ∑ i, ∑ a, ∑ b, ‖cylinderConvolution (dA i a b)‖ * (‖w a‖ * ‖w b‖) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      cylinderConvolution_matrix_principal_energy_opNorm Q n i (A i) (dA i) (hA i) (hdA i) (hreal i) w)
  rw [(hasDerivAt_cylinder_matrix_energy M M' u t v hM hu hsymm).deriv, heq, mul_add]
  rw [← add_assoc]
  calc
    _ ≤ |∑ a, ∑ b, L a b| + |2 * (∑ i, ∑ a, ∑ b, N i a b)| + |2 * (∑ a, E a)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by
      have hcoef : |∑ a, ∑ b, L a b| ≤ ∑ a, ∑ b, ‖M' a b‖ * (‖w a‖ * ‖w b‖) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hL a b))
      have hforce : |2 * (∑ a, E a)| ≤ 2 * (∑ a, ‖w a‖ * ‖f a‖) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        exact mul_le_mul_of_nonneg_left hE (by norm_num)
      exact add_le_add (add_le_add hcoef hN) hforce

/-- For a symmetric cylindrical matrix system the signed energy rate is
controlled by the differentiated coefficient densities and the forcing. -/
theorem abs_deriv_cylinder_matrix_energy_le {ι : Type*} [Fintype ι]
    (Q : ℝ) (n : ℕ) (K : Axis → ι → ι → ℝ) (hK : ∀ i a b, K i a b = K i b a)
    (A dA : Axis → ι → ι → CylinderL1)
    (hA : ∀ i a b, A i a b = A i b a)
    (hdA : ∀ i a b, ⇑(dA i a b) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (A i a b))
    (hreal : ∀ i a b p q, ⟪cylinderConvolution (A i a b) p, q⟫_ℂ =
      ⟪p, cylinderConvolution (A i a b) q⟫_ℂ)
    (M : ℝ → ι → ι → CylinderL2 →L[ℂ] CylinderL2)
    (M' : ι → ι → CylinderL2 →L[ℂ] CylinderL2)
    (u : ℝ → ι → CylinderL2) (t : ℝ) (v f : ι → CylinderL2)
    (hM : ∀ a b, HasDerivAt (fun τ => M τ a b) (M' a b) t)
    (hu : ∀ a, HasDerivAt (fun τ => u τ a) (v a) t)
    (hsymm : ∀ a b x y, ⟪M t a b x, y⟫_ℂ = ⟪x, M t b a y⟫_ℂ)
    (hflow : ∀ a, (∑ b, M t a b (v b)) =
      (∑ i, ∑ b, cylinderCut n (cylinderConvolution (A i a b)
        (cylinderCutDerivative Q n i (cylinderCut n (u t b))))) +
      (∑ i, ∑ b, (K i a b : ℂ) • cylinderCutDerivative Q n i (u t b)) + f a) :
    |deriv (fun τ => ∑ a, ∑ b, (⟪u τ a, M τ a b (u τ b)⟫_ℂ).re) t| ≤
      (∑ a, ∑ b, ‖M' a b‖ * (‖u t a‖ * ‖u t b‖)) +
        (∑ i, ∑ a, ∑ b, ‖dA i a b‖ * (‖u t a‖ * ‖u t b‖)) +
        2 * (∑ a, ‖u t a‖ * ‖f a‖) := by
  refine (abs_deriv_cylinder_matrix_energy_le_opNorm Q n K hK A dA hA hdA hreal M M' u t v f hM hu hsymm hflow).trans ?_
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (cylinderConvolution_norm_le _) (by positivity)

end QG.Scalar.Geometry.AuxiliaryPrice
