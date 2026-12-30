import QG.Scalar.BlackHoles.Microscopic.Residence.MixingBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Conditional diagonal tail bounds for one positive contraction and one normalized Haar mixer. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set WithLp
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder InnerProductSpace

namespace QG.Scalar.Microscopic

private abbrev ResidenceSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

private abbrev residenceMatrixAction (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] (ResidenceSpace n →L[ℂ] ResidenceSpace n) :=
  Matrix.toEuclideanCLM

private abbrev ResidenceCoordinates (n : ℕ) := Σ _ : Fin n, Fin 2

private def residenceBasis (n : ℕ) :
    OrthonormalBasis (ResidenceCoordinates n) ℝ (ResidenceSpace n) :=
  Pi.orthonormalBasis fun _ => Complex.orthonormalBasisOneI

private def residenceGaussianDraw (n : ℕ) (x : ResidenceCoordinates n → ℝ) : ResidenceSpace n :=
  (residenceBasis n).repr.symm (toLp 2 x)

private theorem gaussianDraw_law (n : ℕ) :
    stdGaussian (ResidenceSpace n) =
      (Measure.pi (fun _ : ResidenceCoordinates n => gaussianReal 0 1)).map
        (residenceGaussianDraw n) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis (residenceBasis n)]
  congr 1
  funext x
  exact (residenceBasis n).sum_repr_symm (toLp 2 x)

private theorem gaussianDraw_apply (n : ℕ) (x : ResidenceCoordinates n → ℝ) (i : Fin n) :
    residenceGaussianDraw n x i =
      (x ⟨i, 0⟩ : ℂ) + (x ⟨i, 1⟩ : ℂ) * Complex.I := by
  let z := residenceGaussianDraw n x
  have hz (j : Fin 2) : (Complex.orthonormalBasisOneI.repr (z i)) j = x ⟨i, j⟩ := by
    change (residenceBasis n).repr z ⟨i, j⟩ = _
    simp [z, residenceGaussianDraw]
  apply Complex.ext
  · simpa [Complex.orthonormalBasisOneI_repr_apply] using hz 0
  · simpa [Complex.orthonormalBasisOneI_repr_apply] using hz 1

private theorem gaussianDraw_norm_sq (n : ℕ) (x : ResidenceCoordinates n → ℝ) (i : Fin n) :
    ‖residenceGaussianDraw n x i‖ ^ 2 = x ⟨i, 0⟩ ^ 2 + x ⟨i, 1⟩ ^ 2 := by
  rw [gaussianDraw_apply, Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

private theorem gaussian_exp_square_density (a x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (a * x ^ 2 / 4) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a / 4) * x ^ 2) := by
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero, one_div]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem gaussian_exp_square_integrable {a : ℝ} (ha : a < 2) :
    Integrable (fun x => Real.exp (a * x ^ 2 / 4)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul,
    gaussian_exp_square_density]
  exact (integrable_exp_neg_mul_sq (b := 1 / 2 - a / 4) (by linarith)).const_mul _

private theorem gaussian_exp_square_integral_sq {a : ℝ} (ha : a < 2) :
    (∫ x, Real.exp (a * x ^ 2 / 4) ∂gaussianReal 0 1) ^ 2 = (1 - a / 2)⁻¹ := by
  have hb : 0 < 1 / 2 - a / 4 := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussian_exp_square_density]
  rw [integral_const_mul, integral_gaussian, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  have he : Real.pi / (1 / 2 - a / 4) = (2 * Real.pi) * (1 - a / 2)⁻¹ := by
    rw [show (1 / 2 - a / 4) = (1 / 2) * (1 - a / 2) by ring, div_eq_mul_inv, _root_.mul_inv_rev]
    norm_num
    ring
  rw [he, inv_mul_cancel_left₀ (show 2 * Real.pi ≠ 0 by positivity)]

private theorem residence_inverse_le_exp {a t : ℝ} (ha : a ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    (1 - (a - t) / 2)⁻¹ ≤ Real.exp (a - t / 4) := by
  have h₁ : 0 < 1 - a / 2 := by linarith [ha.2]
  have h₂ : 0 < 1 + t / 2 := by linarith [ht.1]
  have hprod : (1 - a / 2) * (1 + t / 2) ≤ 1 - (a - t) / 2 := by
    nlinarith [mul_nonneg ha.1 ht.1]
  have ha' : (1 - a / 2)⁻¹ ≤ 1 + a := by
    rw [inv_eq_one_div, div_le_iff₀ h₁]
    nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]
  have ht' : (1 + t / 2)⁻¹ ≤ 1 - t / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ h₂]
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  calc
    _ ≤ ((1 - a / 2) * (1 + t / 2))⁻¹ := inv_anti₀ (mul_pos h₁ h₂) hprod
    _ = (1 - a / 2)⁻¹ * (1 + t / 2)⁻¹ := by simp [_root_.mul_inv_rev, mul_comm]
    _ ≤ Real.exp a * Real.exp (-t / 4) :=
      mul_le_mul (ha'.trans (by simpa [add_comm] using Real.add_one_le_exp a))
        (ht'.trans (by simpa [sub_eq_add_neg, neg_div, add_comm] using Real.add_one_le_exp (-t / 4)))
        (inv_nonneg.mpr h₂.le) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private def residenceQuadratic {n : ℕ} (weight : Fin n → ℝ) (z : ResidenceSpace n) : ℝ :=
  ∑ i, weight i * ‖z i‖ ^ 2

private theorem residenceQuadratic_continuous {n : ℕ} (weight : Fin n → ℝ) :
    Continuous (residenceQuadratic weight) := by
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (((PiLp.continuous_apply 2 _ i).norm).pow 2)

private theorem gaussianDiagonal_tail {n : ℕ} (weight : Fin n → ℝ) (hweight : ∀ i, weight i ∈ Icc 0 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (stdGaussian (ResidenceSpace n)) {z | t * ‖z‖ ^ 2 < residenceQuadratic weight z} ≤
      ENNReal.ofReal (Real.exp ((∑ i, weight i) - (n : ℝ) * t / 4)) := by
  let ν := Measure.pi (fun _ : ResidenceCoordinates n => gaussianReal 0 1)
  let f (j : ResidenceCoordinates n) (x : ℝ) := Real.exp ((weight j.1 - t) * x ^ 2 / 4)
  have hf (j : ResidenceCoordinates n) : Integrable (f j) (gaussianReal 0 1) :=
    gaussian_exp_square_integrable (by linarith [(hweight j.1).2, ht.1])
  have hsum (x : ResidenceCoordinates n → ℝ) :
      (residenceQuadratic weight (residenceGaussianDraw n x) - t * ‖residenceGaussianDraw n x‖ ^ 2) / 4 =
        ∑ j : ResidenceCoordinates n, (weight j.1 - t) * x j ^ 2 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    simp only [residenceQuadratic, gaussianDraw_norm_sq, Fin.sum_univ_two]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hm : Measurable (residenceGaussianDraw n) := by
    unfold residenceGaussianDraw
    fun_prop
  rw [gaussianDraw_law, Measure.map_apply hm
    (measurableSet_lt (by fun_prop) (residenceQuadratic_continuous weight).measurable)]
  change ν _ ≤ _
  have hi : Integrable (fun x : ResidenceCoordinates n → ℝ => ∏ j, f j (x j)) ν :=
    Integrable.fintype_prod hf
  calc
    _ ≤ ∫⁻ x : ResidenceCoordinates n → ℝ, ENNReal.ofReal (∏ j, f j (x j)) ∂ν := by
      apply meas_le_lintegral₀ (hi.aemeasurable.ennreal_ofReal)
      intro x hx
      change t * ‖residenceGaussianDraw n x‖ ^ 2 < residenceQuadratic weight (residenceGaussianDraw n x) at hx
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [f, ← Real.exp_sum, ← hsum]
      exact Real.one_le_exp (by linarith)
    _ = ENNReal.ofReal (∏ i : Fin n, (1 - (weight i - t) / 2)⁻¹) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x =>
        Finset.prod_nonneg fun j _ => (Real.exp_pos _).le), integral_fintype_prod_eq_prod, Fintype.prod_sigma]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp only [Fin.prod_univ_two, f, ← pow_two]
      exact gaussian_exp_square_integral_sq (by linarith [(hweight i).2, ht.1])
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ∏ i : Fin n, Real.exp (weight i - t / 4) :=
          Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (by linarith [(hweight i).2, ht.1]))
            fun i _ => residence_inverse_le_exp (hweight i) ht
        _ = _ := by rw [← Real.exp_sum, Finset.sum_sub_distrib]; simp [mul_div_assoc]

private def residenceAction {n : ℕ} (u : LevelMixer n) :
    ResidenceSpace n ≃ₗᵢ[ℂ] ResidenceSpace n :=
  Unitary.linearIsometryEquiv
    ⟨residenceMatrixAction n u.val, by
      constructor
      · rw [← map_star, ← map_mul, Unitary.coe_star_mul_self u, map_one]
      · rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem u.property, map_one]⟩

private def residenceRealAction {n : ℕ} (u : LevelMixer n) :
    ResidenceSpace n ≃ₗᵢ[ℝ] ResidenceSpace n :=
  { (residenceAction u).toLinearEquiv.restrictScalars ℝ with
    norm_map' := (residenceAction u).norm_map }

private theorem residenceAction_apply {n : ℕ} (u : LevelMixer n) (z : ResidenceSpace n) :
    residenceAction u z = toLp 2 (u.val *ᵥ (ofLp z)) := rfl

private def residenceColumn {n : ℕ} (u : LevelMixer n) (i : Fin n) : ResidenceSpace n :=
  toLp 2 (fun j => u.val j i)

private theorem residenceColumn_eq_action {n : ℕ} (u : LevelMixer n) (i : Fin n) :
    residenceColumn u i = residenceAction u (EuclideanSpace.basisFun (Fin n) ℂ i) := by
  rw [residenceAction_apply, EuclideanSpace.basisFun_apply]
  simp only [residenceColumn, EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one]
  rfl

private theorem residenceColumn_norm {n : ℕ} (u : LevelMixer n) (i : Fin n) :
    ‖residenceColumn u i‖ = 1 := by
  rw [residenceColumn_eq_action, (residenceAction u).norm_map]
  exact (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.norm_eq_one i

private theorem residenceAction_column {n : ℕ} (u v : LevelMixer n) (i : Fin n) :
    residenceAction u (residenceColumn v i) = residenceColumn (u * v) i := by
  rw [residenceAction_apply]
  rfl

private theorem unit_vector_residenceColumn {n : ℕ} (i : Fin n)
    (z : ResidenceSpace n) (hz : ‖z‖ = 1) :
    ∃ u : LevelMixer n, residenceColumn u i = z := by
  have hv : Orthonormal ℂ (({i} : Set (Fin n)).domRestrict (fun _ => z)) := by
    rw [orthonormal_iff_ite]
    intro j k
    have h : j = k := Subtype.ext (j.property.trans k.property.symm)
    subst k
    simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, hz]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (ResidenceSpace n) = Fintype.card (Fin n))
  let basis := EuclideanSpace.basisFun (Fin n) ℂ
  let u : LevelMixer n := ⟨basis.toBasis.toMatrix b, basis.toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨u, ?_⟩
  ext j
  change basis.repr (b i) j = z j
  rw [hb i (mem_singleton i)]
  rfl

private theorem stdGaussian_residence_zero {n : ℕ} (i : Fin n) :
    stdGaussian (ResidenceSpace n) {0} = 0 := by
  let ν := Measure.pi (fun _ : ResidenceCoordinates n => gaussianReal 0 1)
  let k : ResidenceCoordinates n := ⟨i, 0⟩
  have hm : Measurable (residenceGaussianDraw n) := by
    unfold residenceGaussianDraw
    fun_prop
  rw [gaussianDraw_law, Measure.map_apply hm (measurableSet_singleton _)]
  refine le_antisymm ((measure_mono (t := (fun x : ResidenceCoordinates n → ℝ => x k) ⁻¹' {0}) ?_).trans ?_)
    bot_le
  · intro x hx
    change residenceGaussianDraw n x = 0 at hx
    have he := congrArg (fun z => (residenceBasis n).repr z k) hx
    simpa [residenceGaussianDraw] using he
  · change ν ((fun x : ResidenceCoordinates n → ℝ => x k) ⁻¹' {0}) ≤ 0
    rw [(measurePreserving_eval (μ := fun _ : ResidenceCoordinates n => gaussianReal 0 1) k).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet]
    let _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    simp

private theorem levelMixerHaar_right {n : ℕ} (v : LevelMixer n) :
    MeasurePreserving (fun u => u * v) (levelMixerHaar n) (levelMixerHaar n) := by
  have hm : Measurable (fun u : LevelMixer n => u * v) := by fun_prop
  have : IsProbabilityMeasure ((levelMixerHaar n).map (fun u => u * v)) :=
    Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.2 inferInstance
  exact ⟨hm, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

private theorem residenceAction_measurable {n : ℕ} :
    Measurable (fun p : LevelMixer n × ResidenceSpace n => residenceAction p.1 p.2) := by
  change Measurable (fun p : LevelMixer n × ResidenceSpace n => residenceMatrixAction n p.1.val p.2)
  fun_prop

private theorem residenceColumn_measurable {n : ℕ} (i : Fin n) :
    Measurable (fun u : LevelMixer n => residenceColumn u i) := by
  have hm : Measurable (fun u : LevelMixer n => fun j => u.val j i) :=
    Measurable.of_eval fun j => (continuous_subtype_val.matrix_elem j i).measurable
  exact ((PiLp.continuous_toLp 2 _).measurable).comp hm

private theorem residenceGaussian_measure_column {n : ℕ} (i : Fin n)
    (S : Set (ResidenceSpace n)) (hS : MeasurableSet S)
    (hscale : ∀ z : ResidenceSpace n, ∀ a : ℝ, 0 < a → (a • z ∈ S ↔ z ∈ S)) :
    (levelMixerHaar n) ((fun u => residenceColumn u i) ⁻¹' S) = stdGaussian (ResidenceSpace n) S := by
  let μ := levelMixerHaar n
  let ν := stdGaussian (ResidenceSpace n)
  let f : LevelMixer n → ResidenceSpace n → ℝ≥0∞ := fun u z =>
    S.indicator 1 (residenceAction u z)
  let g : LevelMixer n → ℝ≥0∞ := fun u => S.indicator 1 (residenceColumn u i)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hS).comp residenceAction_measurable
  have hg : Measurable g := (measurable_const.indicator hS).comp (residenceColumn_measurable i)
  have hcol : ∀ᵐ z ∂ν, (∫⁻ u, f u z ∂μ) = ∫⁻ u, g u ∂μ := by
    have hz₀ : ∀ᵐ z ∂ν, z ≠ 0 := by
      change ν {z | ¬z ≠ 0} = 0
      rw [show {z : ResidenceSpace n | ¬z ≠ 0} = {0} by ext z; simp]
      exact stdGaussian_residence_zero i
    filter_upwards [hz₀] with z hz
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    obtain ⟨v, hv⟩ := unit_vector_residenceColumn i (‖z‖⁻¹ • z) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
    have hfull : z = ‖z‖ • residenceColumn v i := by
      rw [hv, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    have he (u : LevelMixer n) : f u z = g (u * v) := by
      change S.indicator 1 (residenceRealAction u z) = S.indicator 1 (residenceColumn (u * v) i)
      rw [hfull, map_smul]
      have heq : residenceRealAction u (residenceColumn v i) = residenceColumn (u * v) i :=
        residenceAction_column u v i
      rw [heq]
      by_cases hs : residenceColumn (u * v) i ∈ S
      · rw [indicator_of_mem ((hscale _ _ hp).2 hs), indicator_of_mem hs]
        rfl
      · rw [indicator_of_notMem (fun h => hs ((hscale _ _ hp).1 h)), indicator_of_notMem hs]
    simp_rw [he]
    exact (levelMixerHaar_right v).lintegral_comp hg
  calc
    _ = ∫⁻ u, g u ∂μ := by
      change _ = ∫⁻ u, ((fun u => residenceColumn u i) ⁻¹' S).indicator 1 u ∂μ
      exact (lintegral_indicator_one (hS.preimage (residenceColumn_measurable i))).symm
    _ = ∫⁻ z, ∫⁻ u, f u z ∂μ ∂ν := by
      rw [lintegral_congr_ae hcol, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ u, ∫⁻ z, f u z ∂ν ∂μ := (lintegral_lintegral_swap hf.aemeasurable).symm
    _ = ν S := by
      have he (u : LevelMixer n) : (∫⁻ z, f u z ∂ν) = ν S := by
        let e := residenceRealAction u
        have hp : MeasurePreserving e ν ν := ⟨e.continuous.measurable, stdGaussian_map e⟩
        rw [show (∫⁻ z, f u z ∂ν) = ∫⁻ z, S.indicator 1 (e z) ∂ν from rfl,
          ← lintegral_indicator_one hS]
        exact hp.lintegral_comp (measurable_const.indicator hS)
      simp_rw [he, lintegral_const, measure_univ, mul_one]

private def residenceEnergy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z : ResidenceSpace n) : ℝ :=
  (⟪z, residenceMatrixAction n A z⟫_ℂ).re

private theorem residenceEnergy_continuous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (residenceEnergy A) := by
  unfold residenceEnergy
  fun_prop

private theorem residenceEnergy_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z : ResidenceSpace n) (a : ℝ) :
    residenceEnergy A (a • z) = a ^ 2 * residenceEnergy A z := by
  unfold residenceEnergy
  rw [← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right]
  simp [pow_two, mul_assoc]

private theorem residenceEnergy_diagonal {n : ℕ} (weight : Fin n → ℝ) (z : ResidenceSpace n) :
    residenceEnergy (Matrix.diagonal (fun i => (weight i : ℂ))) z = residenceQuadratic weight z := by
  unfold residenceEnergy residenceQuadratic
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (dotProduct (Matrix.diagonal (fun i => (weight i : ℂ)) *ᵥ ofLp z) (star (ofLp z))).re = _
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  change Complex.reCLM (∑ i, (weight i : ℂ) * ofLp z i * star (ofLp z i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rfl

private theorem residenceEnergy_eigen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (z : ResidenceSpace n) :
    residenceEnergy A (residenceAction hA.eigenvectorUnitary z) =
      residenceQuadratic hA.eigenvalues z := by
  let u := hA.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hA' : A * u.val = u.val * D := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change (u.val * D * star u.val) * u.val = _
    rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
  have he : residenceMatrixAction n A (residenceAction u z) =
      residenceAction u (residenceMatrixAction n D z) := by
    change ((residenceMatrixAction n A) * (residenceMatrixAction n u.val)) z =
      ((residenceMatrixAction n u.val) * (residenceMatrixAction n D)) z
    rw [← map_mul, ← map_mul, hA']
  rw [← residenceEnergy_diagonal]
  change (⟪residenceAction u z, residenceMatrixAction n A (residenceAction u z)⟫_ℂ).re =
    (⟪z, residenceMatrixAction n D z⟫_ℂ).re
  rw [he, (residenceAction u).inner_map_map]

private theorem residenceEigenvalues_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hI : (1 - A).PosSemidef) (i : Fin n) :
    hA.1.eigenvalues i ∈ Icc 0 1 := by
  refine ⟨hA.eigenvalues_nonneg i, ?_⟩
  let z := hA.1.eigenvectorBasis i
  have h := (Complex.nonneg_iff.mp (hI.dotProduct_mulVec_nonneg (ofLp z))).1
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at h
  have hn : (dotProduct (star (ofLp z)) (ofLp z)).re = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hA.1.eigenvectorBasis.orthonormal.norm_eq_one i]
    simp
  have he := hA.1.eigenvalues_eq i
  change hA.1.eigenvalues i = (dotProduct (star (ofLp z)) (A *ᵥ ofLp z)).re at he
  rw [← he, hn] at h
  linarith

/-- The diagonal on a basis input after applying the original mixer. -/
def haarBasisDiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : LevelMixer n) (i : Fin n) : ℝ :=
  ((star u.val * A * u.val) i i).re

private theorem haarBasisDiagonal_eq_energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : LevelMixer n) (i : Fin n) :
    haarBasisDiagonal A u i = residenceEnergy A (residenceColumn u i) := by
  unfold haarBasisDiagonal residenceEnergy
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, mul_assoc, Matrix.mul_apply]
  rfl

/-- The Haar tail of one basis diagonal of a fixed positive contraction. -/
theorem haarBasisDiagonal_tail {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hI : (1 - A).PosSemidef)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (levelMixerHaar n) {u | t < haarBasisDiagonal A u i} ≤
      ENNReal.ofReal (Real.exp (A.trace.re - (n : ℝ) * t / 4)) := by
  let S : Set (ResidenceSpace n) := {z | t * ‖z‖ ^ 2 < residenceEnergy A z}
  have hS : MeasurableSet S :=
    measurableSet_lt (by fun_prop) (residenceEnergy_continuous A).measurable
  have hscale (z : ResidenceSpace n) (a : ℝ) (ha : 0 < a) : a • z ∈ S ↔ z ∈ S := by
    change t * ‖a • z‖ ^ 2 < residenceEnergy A (a • z) ↔ t * ‖z‖ ^ 2 < residenceEnergy A z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow, residenceEnergy_smul,
      show t * (a ^ 2 * ‖z‖ ^ 2) = a ^ 2 * (t * ‖z‖ ^ 2) by ring,
      mul_lt_mul_iff_right₀ (sq_pos_of_pos ha)]
  have hs : {u : LevelMixer n | t < haarBasisDiagonal A u i} =
      (fun u => residenceColumn u i) ⁻¹' S := by
    ext u
    change t < haarBasisDiagonal A u i ↔ t * ‖residenceColumn u i‖ ^ 2 <
      residenceEnergy A (residenceColumn u i)
    rw [haarBasisDiagonal_eq_energy, residenceColumn_norm, one_pow, mul_one]
  rw [hs, residenceGaussian_measure_column i S hS hscale]
  let e := residenceRealAction hA.1.eigenvectorUnitary
  have hmap : (stdGaussian (ResidenceSpace n)).map e = stdGaussian (ResidenceSpace n) :=
    stdGaussian_map e
  rw [← hmap, Measure.map_apply e.continuous.measurable hS]
  have he : e ⁻¹' S = {z | t * ‖z‖ ^ 2 < residenceQuadratic hA.1.eigenvalues z} := by
    ext z
    change t * ‖e z‖ ^ 2 < residenceEnergy A (residenceAction hA.1.eigenvectorUnitary z) ↔ _
    rw [e.norm_map, residenceEnergy_eigen]
    rfl
  rw [he]
  have htrace : A.trace.re = ∑ i, hA.1.eigenvalues i := by
    rw [hA.1.trace_eq_sum_eigenvalues]
    change Complex.reCLM (∑ i : Fin n, (hA.1.eigenvalues i : ℂ)) = _
    rw [map_sum]
    simp
  rw [htrace]
  exact gaussianDiagonal_tail _ (residenceEigenvalues_mem A hA hI) ht

/-- Simultaneous Haar tail over the full basis of the original dimension. -/
theorem haarBasisDiagonal_all_tail {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hI : (1 - A).PosSemidef)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (levelMixerHaar n) {u | ∃ i, t < haarBasisDiagonal A u i} ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (A.trace.re - (n : ℝ) * t / 4)) := by
  rw [show {u : LevelMixer n | ∃ i, t < haarBasisDiagonal A u i} =
    ⋃ i : Fin n, {u | t < haarBasisDiagonal A u i} by ext u; simp]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  exact (Finset.sum_le_sum (fun i _ => haarBasisDiagonal_tail A hA hI i ht)).trans_eq (by simp)

theorem haarBasisDiagonal_all_tail_of_normalizedTrace {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (hI : (1 - A).PosSemidef)
    {t : ℝ} (ht : t ∈ Icc 0 1) (htrace : A.trace.re / (n : ℝ) ≤ t / 8) :
    (levelMixerHaar n) {u | ∃ i, t < haarBasisDiagonal A u i} ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * t / 8)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound := (div_le_iff₀ hnR).mp htrace
  refine (haarBasisDiagonal_all_tail A hA hI ht).trans ?_
  gcongr
  linarith

end QG.Scalar.Microscopic
