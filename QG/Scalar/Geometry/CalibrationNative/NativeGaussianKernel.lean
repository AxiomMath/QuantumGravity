import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The complex reproducing kernel of the finite native mesh, with
Lebesgue measure and the ordinary coherent normalization. -/

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry.NativeGaussianKernel

private def realCoordinate {ι : Type*} [Fintype ι] (z : EuclideanSpace ℂ ι) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim (fun i => (z i).re) (fun i => (z i).im))

private def realCoordinateIsometry (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun := realCoordinate
  invFun z := WithLp.toLp 2 fun i => ⟨z (.inl i), z (.inr i)⟩
  left_inv z := by ext i; rfl
  right_inv z := by ext i; cases i <;> rfl
  map_add' z w := by ext i; cases i <;> rfl
  map_smul' c z := by
    ext i
    cases i with
    | inl i => exact Complex.smul_re c (z i)
    | inr i => exact Complex.smul_im c (z i)
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ‖(z i).re‖ ^ 2 + ‖(z i).im‖ ^ 2 = ‖z i‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring

/-- Ordinary complex-product Lebesgue measure is the real inner-product
Lebesgue measure of the Euclidean coefficient space. -/
theorem complex_volume_preserving_toLp (ι : Type*) [Fintype ι] :
    MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℂ)) := by
  let e := realCoordinateIsometry ι
  let a : (ι → ℂ) → ι → ℝ × ℝ := fun z i => Complex.measurableEquivRealProd (z i)
  let b := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  let c := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm
  have ha : MeasurePreserving a :=
    volume_preserving_pi (fun _ : ι => Complex.volume_preserving_equiv_real_prod)
  have hb : MeasurePreserving b := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
  have hc : MeasurePreserving c :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι => ℝ)
  have h := e.symm.measurePreserving.comp
    ((PiLp.volume_preserving_toLp (ι ⊕ ι)).comp (hc.comp (hb.comp ha)))
  convert h using 1
  funext z
  ext i; rfl

private def factor (a : ℂ) (x : ℝ) : ℂ := Complex.exp (-((x : ℂ)^2) + a * x)

private theorem factor_integrable (a : ℂ) : Integrable (factor a) := by
  change Integrable (fun x : ℝ => Complex.exp (-((x : ℂ)^2) + a * x))
  simpa only [neg_one_mul, add_zero] using
    (integrable_cexp_quadratic (b := 1) (by simp) a 0)

private theorem factor_integral (a : ℂ) :
    (∫ x, factor a x) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (a ^ 2 / 4) := by
  simpa [factor, div_neg] using integral_cexp_quadratic (b := -1) (by norm_num) a 0

private theorem complexKernel_split (u v : ℂ) (z : ℝ × ℝ) :
    let k := Complex.measurableEquivRealProd.symm z
    Complex.exp (-((‖k‖ ^ 2 : ℝ) : ℂ) + conj u * k + conj k * v) =
      factor (conj u + v) z.1 * factor (I * (conj u - v)) z.2 := by
  dsimp only
  rw [factor, factor, ← Complex.exp_add]
  congr 1
  have hK : Complex.measurableEquivRealProd.symm z = (z.1 : ℂ) + z.2 * I := by
    apply Complex.ext <;> simp
  have hn : ‖Complex.measurableEquivRealProd.symm z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  rw [hn,hK]
  push_cast
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

private theorem complexKernel_integrable (u v : ℂ) :
    Integrable (fun k : ℂ => Complex.exp (-((‖k‖ ^ 2 : ℝ) : ℂ) + conj u * k + conj k * v)) := by
  let e := Complex.measurableEquivRealProd
  rw [← (Complex.volume_preserving_equiv_real_prod.symm e).integrable_comp_emb e.symm.measurableEmbedding]
  simp only [Function.comp_def,show e = Complex.measurableEquivRealProd from rfl,complexKernel_split]
  exact (factor_integrable _).mul_prod (factor_integrable _)

private theorem complexKernel_integral (u v : ℂ) :
    (∫ k : ℂ, Complex.exp (-((‖k‖ ^ 2 : ℝ) : ℂ) + conj u * k + conj k * v)) =
      (Real.pi : ℂ) * Complex.exp (conj u * v) := by
  let e := Complex.measurableEquivRealProd
  rw [← (Complex.volume_preserving_equiv_real_prod.symm e).integral_comp e.symm.measurableEmbedding]
  simp only [show e = Complex.measurableEquivRealProd from rfl,complexKernel_split]
  change (∫ z, factor (conj u + v) z.1 * factor (I * (conj u - v)) z.2
    ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod_mul,factor_integral,factor_integral,mul_mul_mul_comm,← Complex.cpow_add _ _
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),← Complex.exp_add]
  norm_num
  congr 2
  rw [mul_pow,Complex.I_sq]
  ring

private theorem euclideanKernel_split {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℂ ι) (z : ι → ℂ) :
    let k := WithLp.toLp 2 z
    Complex.exp (-((‖k‖ ^ 2 : ℝ) : ℂ) + ⟪u,k⟫_ℂ + ⟪k,v⟫_ℂ) =
      ∏ i, Complex.exp (-((‖z i‖ ^ 2 : ℝ) : ℂ) + conj (u i) * z i + conj (z i) * v i) := by
  dsimp only
  rw [← Complex.exp_sum]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,Pi.star_apply,Complex.star_def]
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_comm]

/-- The finite complex Gaussian is reproducing against both ordinary
Bargmann kernels. The formula includes the zero-dimensional plane. -/
theorem gaussian_reproducing {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    let K (z : EuclideanSpace ℂ ι) := Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) + ⟪u,z⟫_ℂ + ⟪z,v⟫_ℂ)
    Integrable K ∧ (∫ z, K z) = (Real.pi : ℂ) ^ Fintype.card ι * Complex.exp ⟪u,v⟫_ℂ := by
  intro K
  have he := complex_volume_preserving_toLp ι
  have hEq : K ∘ (MeasurableEquiv.toLp 2 (ι → ℂ)) =
      fun z : ι → ℂ => ∏ i, Complex.exp (-((‖z i‖ ^ 2 : ℝ) : ℂ) + conj (u i) * z i + conj (z i) * v i) :=
    funext (euclideanKernel_split u v)
  constructor
  · rw [← he.integrable_comp_emb (MeasurableEquiv.toLp 2 _).measurableEmbedding,hEq]
    exact Integrable.fintype_prod fun i => complexKernel_integrable (u i) (v i)
  · rw [← he.integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    change (∫ z, (K ∘ MeasurableEquiv.toLp 2 (ι → ℂ)) z) = _
    rw [hEq, integral_fintype_prod_volume_eq_prod (f := fun i (k : ℂ) =>
      Complex.exp (-((‖k‖ ^ 2 : ℝ) : ℂ) + conj (u i) * k + conj k * v i))]
    simp only [complexKernel_integral,Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ,
      ← Complex.exp_sum,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,Complex.star_def]
    congr 2
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end QG.Scalar.Geometry.NativeGaussianKernel
