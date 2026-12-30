import QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalProduct

/-! Exact angular Plancherel for a frozen scalar product difference. -/

noncomputable section

open Filter MeasureTheory
open scoped Convolution FourierTransform InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry
open private angularRep angularUnit angularFactor angularRep_qmp angularRep_memLp angularRep_norm
  toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel
open private radialAngularProductSpectrum_memLp from QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem flight_frame_plancherel {d f : Space3 → ℂ} (hd : Measurable d)
    (hi : Integrable d) (hf : Measurable f) (hfi : Integrable f) (hL : MemLp f 2 volume)
    (r : ℝ) :
    let g := fun k => radialAngularProductSpectrum d f k - (r:ℂ) * f k
    MemLp g 2 volume ∧
    (∫ k, ‖g k‖^2) =
      ∫ x, ‖(radialAngularInverse d x - (r:ℂ)) * radialAngularInverse f x‖^2 := by
  intro g
  let P := radialAngularProductSpectrum d f
  have hP₁ : Integrable P :=
    (hi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hfi).const_mul (radialAngularFactor : ℂ)
  have hP₂ : MemLp P 2 volume := radialAngularProductSpectrum_memLp hd hf hi hL
  have hg₁ : Integrable g := hP₁.sub (hfi.const_mul (r : ℂ))
  have hg₂ : MemLp g 2 volume := hP₂.sub (hL.const_mul (r : ℂ))
  let F : FourierLp := 𝓕⁻ (hg₂.toLp g)
  let hF := Lp.memLp F
  have hsplit : g = P + (-(r : ℂ)) • f := by
    funext k
    simp only [g, P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]
  have hcont : Continuous (fun z : Space3 × Space3 => ((-innerₗ Space3) z.1) z.2) := by
    change Continuous (fun z : Space3 × Space3 => -⟪z.1, z.2⟫_ℝ)
    fun_prop
  have hFourier : 𝓕⁻ g = 𝓕⁻ P + (-(r : ℂ)) • 𝓕⁻ f := by
    rw [hsplit]
    change VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Space3)
      (P + (-(r : ℂ)) • f) =
      VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Space3) P +
        (-(r : ℂ)) • VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Space3) f
    have hscaled : Integrable ((-(r : ℂ)) • f) := hfi.const_mul _
    rw [VectorFourier.fourierIntegral_add Real.continuous_fourierChar hcont hP₁ hscaled,
      VectorFourier.fourierIntegral_const_smul]
  have hphysical (x : Space3) :
      radialAngularInverse g x = (radialAngularInverse d x - (r : ℂ)) * radialAngularInverse f x := by
    calc
      _ = radialAngularInverse P x - (r : ℂ) * radialAngularInverse f x := by
        simp only [radialAngularInverse, hFourier, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by
        rw [show radialAngularInverse P x = radialAngularInverse d x * radialAngularInverse f x
          from radialAngularInverse_product hi hfi x, sub_mul]
  refine ⟨hg₂, ?_⟩
  calc
    (∫ k, ‖g k‖^2) = ‖hg₂.toLp g‖ ^ 2 := (toLp_norm_sq hg₂).symm
    _ = ‖(angularRep_memLp hF).toLp (angularRep (⇑F))‖ ^ 2 := by
      rw [angularRep_norm hF, Lp.toLp_coeFn]
      exact congrArg (fun c : ℝ => c ^ 2) ((Lp.fourierTransformₗᵢ Space3 ℂ).symm.norm_map _).symm
    _ = ∫ x, ‖angularRep (⇑F) x‖ ^ 2 := toLp_norm_sq (angularRep_memLp hF)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [angularRep_qmp.ae (QG.Geometry.fourierInv_ae_eq_Lp hg₁ hg₂)] with x hx
      have he : angularRep (⇑F) x = radialAngularInverse g x := by
        change angularFactor • F (angularUnit⁻¹ • x) =
          (radialAngularFactor : ℂ) * 𝓕⁻ g ((2 * Real.pi)⁻¹ • x)
        rw [← hx, Complex.real_smul]
        rfl
      rw [he, hphysical]

end QG.Scalar.Fields
