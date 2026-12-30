import QG.Scalar.Fields.Peierls.WaitBoundaryFourier
import QG.Scalar.Fields.Peierls.WaitMomentumRemainder

/-! The inverse of the angular Fourier transform on real spatial slots. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry
open private angularScaleLp angularScaleLp_ae angularRep angularRep_qmp angularRep_memLp
  angularUnit angularUnit_pos angularFactor angularFactor_sq from QG.Scalar.Geometry.Dirichlet.Plancherel
open private angularInv_toLp_ae from QG.Scalar.Fields.Peierls.PeierlsBoundarySpatial
open private fourier_ae_eq_Lp_of_integrable from QG.Scalar.Fields.Peierls.WaitMomentumRemainder

private def complexAngularForward : FourierLp →L[ℝ] FourierLp :=
  angularScaleLp ∘L (Lp.fourierTransformₗᵢ Space3 ℂ).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private def complexAngularInverse : FourierLp →L[ℝ] FourierLp :=
  angularScaleLp ∘L (Lp.fourierTransformₗᵢ Space3 ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private theorem fourier_angularRep (f : Space3 → ℂ) (k : Space3) :
    𝓕 (angularRep f) k = (angularUnit ^ 3 * angularFactor) • 𝓕 f (angularUnit • k) := by
  rw [Real.fourier_eq',Real.fourier_eq']
  let ψ (x : Space3) := Complex.exp (-(↑(2 * Real.pi * ⟪x, angularUnit • k⟫_ℝ) * Complex.I)) • f x
  have he : 𝓕 (angularRep f) k = ∫ x, angularFactor • ψ (angularUnit⁻¹ • x) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    have h : ⟪angularUnit⁻¹ • x,angularUnit • k⟫_ℝ = ⟪x,k⟫_ℝ := by
      rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ angularUnit_pos.ne',one_mul]
    simp only [ψ,h,angularRep]
    simp only [Complex.real_smul,smul_eq_mul]
    rw [show -2 * Real.pi * ⟪x,k⟫_ℝ = -(2 * Real.pi * ⟪x,k⟫_ℝ) by ring,
      Complex.ofReal_neg,neg_mul]
    ring
  rw [Real.fourier_eq'] at he
  rw [he,integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume ψ angularUnit_pos.le]
  simp [ψ,finrank_euclideanSpace,Fintype.card_fin]
  ring

private theorem forward_inverse_schwartz (s : 𝓢(Space3, ℂ)) :
    complexAngularForward (complexAngularInverse (s.toLp 2 volume)) = s.toLp 2 volume := by
  let g : 𝓢(Space3, ℂ) := 𝓕⁻ s
  let h := angularRep (⇑g)
  have h₁ : Integrable h := ((g.integrable.comp_smul (inv_ne_zero angularUnit_pos.ne'))).smul angularFactor
  have h₂ : MemLp h 2 volume := angularRep_memLp (g.memLp 2 volume)
  have he : complexAngularInverse (s.toLp 2 volume) = h₂.toLp h := by
    change angularScaleLp (𝓕⁻ (s.toLp 2 volume)) = _
    rw [SchwartzMap.toLp_fourierInv_eq]
    apply Lp.ext
    refine (angularScaleLp_ae (g.toLp 2 volume)).trans ?_
    filter_upwards [angularRep_qmp.ae (g.coeFn_toLp 2 volume),h₂.coeFn_toLp] with x hx hy
    rw [hy]
    change angularFactor • (g.toLp 2 volume) (angularUnit⁻¹ • x) = angularFactor • g (angularUnit⁻¹ • x)
    rw [hx]
  rw [he]
  apply Lp.ext
  apply (angularScaleLp_ae _).trans
  filter_upwards [angularRep_qmp.ae (fourier_ae_eq_Lp_of_integrable h₁ h₂).symm,
    s.coeFn_toLp 2 volume] with k hk hs
  rw [hs]
  change angularFactor • (𝓕 (h₂.toLp h) : FourierLp) (angularUnit⁻¹ • k) = s k
  rw [hk,show h = angularRep (⇑g) from rfl,fourier_angularRep]
  simp only [smul_inv_smul₀ angularUnit_pos.ne', ← SchwartzMap.fourier_coe,
    show 𝓕 g = s from FourierTransform.fourier_fourierInv_eq s, smul_smul]
  rw [show angularFactor * (angularUnit ^ 3 * angularFactor) = 1 by
    calc
      _ = angularFactor ^ 2 * angularUnit ^ 3 := by ring
      _ = 1 := angularFactor_sq,one_smul]

private theorem complexAngularForward_inverse (s : FourierLp) :
    complexAngularForward (complexAngularInverse s) = s := by
  have he := (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top).equalizer
      (complexAngularForward.continuous.comp complexAngularInverse.continuous) continuous_id
      (funext forward_inverse_schwartz)
  exact congrFun he s

/-- The angular Fourier transform of the actual real inverse field has
the prescribed spectrum. The inverse field uses the same Lebesgue
normalization as the free configuration and momentum. -/
theorem angularFourierL2_inverseReal {f : Space3 → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) (hR : (fun k => conj (f (-k))) =ᵐ[volume] f)
    (h : MemLp (inverseReal f) 2 volume) :
    ⇑(angularFourierL2 (h.toLp (inverseReal f))) =ᵐ[volume] f := by
  have he : Complex.ofRealCLM.compLpL 2 volume (h.toLp (inverseReal f)) =
      complexAngularInverse (h₂.toLp f) := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (h.toLp (inverseReal f)),
      h.coeFn_toLp, angularInv_toLp_ae h₁ h₂ hR] with x hx hf hInv
    exact hx.trans ((congrArg Complex.ofReal hf).trans hInv.symm)
  change ⇑(complexAngularForward (Complex.ofRealCLM.compLpL 2 volume (h.toLp (inverseReal f)))) =ᵐ[volume] f
  rw [he,complexAngularForward_inverse]
  exact h₂.coeFn_toLp

end QG.Scalar.Fields
