import QG.Scalar.Geometry.Dirichlet.ScalarDilationDecay

/-! A uniform spectral estimate for the difference quotient of a scalar
inverse Fourier field on the canonical dilation orbit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology FourierTransform InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry
open ScalarModel
open private angularUnit angularUnit_pos angularFactor angularRep inverseReal_eq_angularInv
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private fourier_ae_eq_Lp real_inverse_symmetry
  from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared

private theorem inverseReal_of_dilate (S : Space3 → ℂ) {L : ℝ} (hL : 0 < L) (x : Space3) :
    inverseReal (fun k => (L : ℂ)^2 * S (L • k)) x = L⁻¹ * inverseReal S (L⁻¹ • x) := by
  let f : Space3 → ℂ := fun k => cis ⟪k, L⁻¹ • x⟫_ℝ * S k
  have he : (fun k : Space3 => cis ⟪k, x⟫_ℝ * ((L : ℂ)^2 * S (L • k))) =
      fun k => (L : ℂ)^2 * f (L • k) := by
    funext k
    dsimp only [f]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc L, mul_inv_cancel₀ hL.ne', one_mul]
    ring
  unfold inverseReal
  rw [he, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f L (hR := hL.le),
    finrank_euclideanSpace_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.smul_re]
  change _ * (L ^ 2 * ((L ^ 3)⁻¹ * (∫ k, f k).re)) = L⁻¹ * (_ * (∫ k, f k).re)
  field_simp [hL.ne']

/-- The energy-spectrum quotient of a single inverse Fourier field. -/
def dilationSpectrumQuotient (S : Space3 → ℂ) (L : ℝ) (k : Space3) : ℂ :=
  ((L - 1)⁻¹ : ℝ) • ((L : ℂ)^2 * S (L • k) - S k)

private theorem inverseReal_of_quotient {S : Space3 → ℂ} (hS : Integrable S)
    {L : ℝ} (hL : 0 < L) (x : Space3) :
    inverseReal (dilationSpectrumQuotient S L) x =
      (L - 1)⁻¹ * (L⁻¹ * inverseReal S (L⁻¹ • x) - inverseReal S x) := by
  have hc : ∀ k : Space3, ‖cis ⟪k, x⟫_ℝ‖ = 1 := by
    intro k
    simp only [cis, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hi (T : Space3 → ℂ) (hT : Integrable T) :
      Integrable (fun k => cis ⟪k, x⟫_ℝ * T k) := by
    refine hT.norm.mono' (Continuous.aestronglyMeasurable ?_ |>.mul hT.aestronglyMeasurable)
      (.of_forall fun k => by rw [norm_mul, hc, one_mul])
    unfold cis
    fun_prop
  have hs : Integrable (fun k => (L : ℂ)^2 * S (L • k)) :=
    (hS.comp_smul hL.ne').const_mul _
  have hID := inverseReal_of_dilate S hL x
  unfold inverseReal at hID
  unfold inverseReal dilationSpectrumQuotient
  have hIntegrand : (fun k : Space3 => cis ⟪k, x⟫_ℝ * (L - 1)⁻¹ • ((L : ℂ)^2 * S (L • k) - S k)) =
      fun k => (L - 1)⁻¹ • (cis ⟪k, x⟫_ℝ * ((L : ℂ)^2 * S (L • k)) - cis ⟪k, x⟫_ℝ * S k) := by
    funext k
    simp only [Complex.real_smul]
    ring
  rw [hIntegrand, integral_smul, integral_sub (hi _ hs) (hi _ hS), Complex.smul_re, Complex.sub_re]
  linear_combination (L - 1)⁻¹ * hID

private def physicalEnvelope (B D : ℝ) (x : Space3) : ℝ :=
  32 * (B + 3 * D) / bracket x ^ 4

private theorem integrable_physicalEnvelope (B D : ℝ) : Integrable (physicalEnvelope B D) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4)
    (by norm_num [Space3])
  refine (h.const_mul (32 * (B + 3 * D))).congr (.of_forall fun x => ?_)
  simp only [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2), Real.rpow_two,
    physicalEnvelope, div_eq_mul_inv, bracket]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]

private theorem spectrum_bounded_by_envelope {S : Space3 → ℂ}
    (h₁ : Integrable S) (h₂ : MemLp S 2 volume)
    (hf : ∀ k, conj (S (-k)) = S k) {E : Space3 → ℝ}
    (hE : Integrable E) (hb : ∀ x, |inverseReal S x| ≤ E x) :
    ∀ᵐ k ∂(volume : Measure Space3), ‖S k‖ ≤
      ∫ x, angularFactor⁻¹ * E (angularUnit • x) := by
  have hFactor : 0 < angularFactor := Real.rpow_pos_of_pos angularUnit_pos _
  let G : Space3 → ℂ := 𝓕⁻ S
  have hReal (x : Space3) : ((G x).re : ℂ) = G x := by
    have hi := congrArg Complex.im (real_inverse_symmetry hf x)
    rw [Complex.conj_im] at hi
    apply Complex.ext <;> simp [show (G x).im = 0 by dsimp [G]; linarith]
  have hFormula (x : Space3) : G x = angularFactor⁻¹ • (inverseReal S (angularUnit • x) : ℂ) := by
    rw [inverseReal_eq_angularInv, angularRep, inv_smul_smul₀ angularUnit_pos.ne',
      Complex.smul_re, smul_eq_mul, Complex.ofReal_mul, hReal, ← Complex.real_smul,
      smul_smul, inv_mul_cancel₀ hFactor.ne', one_smul]
  have hGae : G =ᵐ[volume] (⇑(𝓕⁻ (h₂.toLp S) : FourierLp)) :=
    QG.Geometry.fourierInv_ae_eq_Lp h₁ h₂
  have hG₂ : MemLp G 2 volume := (memLp_congr_ae hGae).2 (Lp.memLp _)
  have hi : Integrable (fun x => angularFactor⁻¹ * E (angularUnit • x)) :=
    (hE.comp_smul angularUnit_pos.ne').const_mul _
  have hGn (x : Space3) : ‖G x‖ ≤ angularFactor⁻¹ * E (angularUnit • x) := by
    rw [hFormula, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hFactor.le), Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _) (inv_nonneg.mpr hFactor.le)
  have hG : Integrable G := hi.mono' hG₂.aestronglyMeasurable (.of_forall hGn)
  have heq : hG₂.toLp G = (𝓕⁻ (h₂.toLp S) : FourierLp) :=
    Lp.ext (hG₂.coeFn_toLp.trans hGae)
  have hId := fourier_ae_eq_Lp hG hG₂
  have hInv : (𝓕 (𝓕⁻ (h₂.toLp S) : FourierLp) : FourierLp) = h₂.toLp S :=
    (Lp.fourierTransformₗᵢ Space3 ℂ).apply_symm_apply _
  rw [heq, hInv] at hId
  filter_upwards [hId, h₂.coeFn_toLp] with k hk hfk
  rw [← hfk, ← hk]
  exact (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans
    (integral_mono hG.norm hi hGn)

/-- The uniform bound depends on the two physical decay constants and holds
for all positive dilations between one half and two, except the base point. -/
theorem dilationSpectrumQuotient_uniform {S : Space3 → ℂ}
    (h₁ : Integrable S) (h₂ : MemLp S 2 volume) (hSym : ∀ k, conj (S (-k)) = S k)
    (hS : ContDiff ℝ 1 (inverseReal S)) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h0 : ∀ x, |inverseReal S x| ≤ B / bracket x ^ 4)
    (h1 : ∀ x i, |partialD (inverseReal S) i x| ≤ D / bracket x ^ 5) :
    ∃ C ≥ 0, ∀ L ∈ Icc (1 / 2 : ℝ) 2, L ≠ 1 →
      ∀ᵐ k ∂(volume : Measure Space3), ‖dilationSpectrumQuotient S L k‖ ≤ C := by
  have hFactor : 0 < angularFactor := Real.rpow_pos_of_pos angularUnit_pos _
  refine ⟨∫ x, angularFactor⁻¹ * physicalEnvelope B D (angularUnit • x),
    integral_nonneg (fun _ => by dsimp [physicalEnvelope, bracket]; positivity), ?_⟩
  intro L hL hne
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hLp.ne'
  refine spectrum_bounded_by_envelope ?_ ?_ ?_ (integrable_physicalEnvelope B D) ?_
  · exact (((h₁.comp_smul hLp.ne').const_mul ((L : ℂ)^2)).sub h₁).smul ((L - 1)⁻¹ : ℝ)
  · have hm := h₂.aestronglyMeasurable.comp_quasiMeasurePreserving hq
    have h₂' : MemLp (fun k => S (L • k)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hm).2
        (((memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).1 h₂).comp_smul hLp.ne')
    exact (((h₂'.const_mul ((L : ℂ)^2)).sub h₂).const_smul ((L - 1)⁻¹ : ℝ))
  · intro k
    simp only [dilationSpectrumQuotient, Complex.real_smul, map_mul, map_sub, map_pow,
      Complex.conj_ofReal, smul_neg, hSym]
  · intro x
    rw [inverseReal_of_quotient h₁ hLp, abs_mul, abs_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).2
      (dilation_quotient_physical_bound hS hB hD h0 h1 hL x)

end QG.Scalar.Geometry
