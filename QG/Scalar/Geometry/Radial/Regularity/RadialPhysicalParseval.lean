import QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared

/-! Exact angular Plancherel on the real, Hermitian slice. This is the
isometric form needed for the lower comparison with Fourier energy. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal FourierTransform ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel
open private angularRep angularScaleLp angularRep_qmp angularScaleLp_ae angularScaleLp_norm
  realInverseAngular realInverseAngular_toLp_ae inverseReal_eq_angularInv
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private real_inverse_symmetry from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared

/-- For a Hermitian spectrum the real physical inverse loses no L² norm.
The Fourier and physical norms use Lebesgue measure in the angular
normalization, in dimension three. -/
theorem radial_inverseReal_lpNorm_eq {f : Space3 → ℂ} (hf : Integrable f)
    (h₂ : MemLp f 2 volume) (hs : ∀ k, conj (f (-k)) = f k) :
    MemLp (inverseReal f) 2 volume ∧ lpNorm (inverseReal f) 2 volume = lpNorm f 2 volume := by
  let F := h₂.toLp f
  let U := angularScaleLp (𝓕⁻ F)
  let V := realInverseAngular F
  have hV : ⇑V =ᵐ[volume] inverseReal f := realInverseAngular_toLp_ae hf h₂
  have hP : MemLp (inverseReal f) 2 volume := (Lp.memLp V).ae_eq hV
  have hPU : ∀ᵐ x ∂volume, ‖U x‖ = ‖inverseReal f x‖ := by
    have hFourier := angularRep_qmp.ae (QG.Geometry.fourierInv_ae_eq_Lp hf h₂)
    filter_upwards [angularScaleLp_ae (𝓕⁻ F), hFourier] with x hx hk
    have hReal (y : Space3) : ((𝓕⁻ f y).re : ℂ) = 𝓕⁻ f y := by
      have hi := congrArg Complex.im (real_inverse_symmetry hs y)
      rw [Complex.conj_im] at hi
      apply Complex.ext <;> simp [show (𝓕⁻ f y).im = 0 by linarith]
    rw [hx]
    dsimp only [angularRep] at hk ⊢
    rw [← hk, ← hReal]
    rw [inverseReal_eq_angularInv]
    simp only [angularRep, Complex.smul_re, norm_smul, Complex.norm_real]
  refine ⟨hP, ?_⟩
  have hEq : lpNorm (inverseReal f) 2 volume = ‖U‖ := by
    rw [lpNorm, Lp.norm_def, eLpNorm_congr_norm_ae
      (Lp.memLp U).aestronglyMeasurable hP.aestronglyMeasurable hPU]
  rw [hEq]
  change ‖angularScaleLp (𝓕⁻ F)‖ = _
  rw [angularScaleLp_norm]
  change ‖(Lp.fourierTransformₗᵢ Space3 ℂ).symm F‖ = _
  rw [(Lp.fourierTransformₗᵢ Space3 ℂ).symm.norm_map]
  exact Lp.norm_toLp f h₂

end QG.Scalar.Geometry
