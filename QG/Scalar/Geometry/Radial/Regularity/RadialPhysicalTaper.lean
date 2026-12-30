import QG.Scalar.Geometry.Radial.Evolution.RadialBandTaper
import QG.Scalar.Geometry.CalibrationNative.NativeScalarFourierPair
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The same real Fourier taper acting on spatial Lebesgue L². -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry

open QG.ScalarModel

open private realInverseAngular realInverseAngular_norm realInverseAngular_toLp_ae
  spectralMultiplier spectralMultiplier_norm spectralMultiplier_ae
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private realInverseAngular_symmetric_norm from QG.Scalar.Geometry.CalibrationNative.NativeScalarFourierPair

local instance : InnerProductSpace ℝ FourierLp := InnerProductSpace.rclikeToReal ℂ FourierLp

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem realInverseAngular_opNorm : ‖realInverseAngular‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    simpa only [one_mul] using realInverseAngular_norm)

private theorem adjoint_contract_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT : ‖T‖ ≤ 1) {f : E} (hf : ‖T f‖ = ‖f‖) :
    T.adjoint (T f) = f := by
  let v := T.adjoint (T f)
  have hAdj : ‖T.adjoint‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have hV : ‖v‖ ≤ ‖f‖ := by
    simpa only [one_mul,hf] using T.adjoint.le_of_opNorm_le hAdj (T f)
  have hInner : ⟪v, f⟫_ℝ = ‖f‖ ^ 2 := by
    change ⟪T.adjoint (T f), f⟫_ℝ = _
    rw [T.adjoint_inner_left, real_inner_self_eq_norm_sq, hf]
  have hSq := norm_sub_sq_real v f
  rw [hInner] at hSq
  have he : ‖v-f‖ ^ 2 ≤ 0 := by
    nlinarith only [hSq,pow_le_pow_left₀ (norm_nonneg _) hV 2]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [he,sq_nonneg ‖v-f‖]))

private def angularAdjoint : PhysicalL2 →L[ℝ] FourierLp :=
  ContinuousLinearMap.adjoint realInverseAngular

private theorem angularAdjoint_opNorm : ‖angularAdjoint‖ ≤ 1 := by
  calc
    ‖angularAdjoint‖ = ‖realInverseAngular‖ := LinearIsometryEquiv.norm_map
      ContinuousLinearMap.adjoint realInverseAngular
    _ ≤ _ := realInverseAngular_opNorm

private theorem angularAdjoint_left (u : PhysicalL2) (v : FourierLp) :
    (⟪angularAdjoint u, v⟫_ℂ).re = ⟪u, realInverseAngular v⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left realInverseAngular v u

private theorem angularAdjoint_right (u : PhysicalL2) (v : FourierLp) :
    (⟪v, angularAdjoint u⟫_ℂ).re = ⟪realInverseAngular v,u⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right realInverseAngular v u

private theorem angularAdjoint_apply {f : FourierLp} (hf : ‖realInverseAngular f‖ = ‖f‖) :
    angularAdjoint (realInverseAngular f) = f :=
  adjoint_contract_apply realInverseAngular realInverseAngular_opNorm hf

private theorem taper_complex_norm {χ : Space3 → ℝ}
    (hχ : ∀ k, χ k ∈ Icc 0 1) (k : Space3) : ‖(χ k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (hχ k).1]
  exact (hχ k).2

private def taperSpectrum {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) : FourierLp →L[ℝ] FourierLp :=
  spectralMultiplier (Complex.continuous_ofReal.measurable.comp hχM) (taper_complex_norm hχ)

private theorem taperSpectrum_ae {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) (f : FourierLp) :
    ⇑(taperSpectrum hχM hχ f) =ᵐ[volume] fun k => (χ k : ℂ) * f k :=
  spectralMultiplier_ae _ _ _

/-- Apply the real Fourier multiplier between the angular transform and
its adjoint in the real physical Hilbert space. -/
def radialPhysicalTaper {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) : PhysicalL2 →L[ℝ] PhysicalL2 :=
  realInverseAngular ∘L taperSpectrum hχM hχ ∘L angularAdjoint

theorem radialPhysicalTaper_norm {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) (u : PhysicalL2) :
    ‖radialPhysicalTaper hχM hχ u‖ ≤ ‖u‖ := by
  calc
    _ ≤ ‖taperSpectrum hχM hχ (angularAdjoint u)‖ := realInverseAngular_norm _
    _ ≤ ‖angularAdjoint u‖ := spectralMultiplier_norm _ _ _
    _ ≤ _ := by simpa only [one_mul] using angularAdjoint.le_of_opNorm_le angularAdjoint_opNorm u

theorem radialPhysicalTaper_inner {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) (u v : PhysicalL2) :
    ⟪radialPhysicalTaper hχM hχ u,v⟫_ℝ = ⟪u,radialPhysicalTaper hχM hχ v⟫_ℝ := by
  let F := angularAdjoint u
  let G := angularAdjoint v
  change ⟪realInverseAngular (taperSpectrum hχM hχ F), v⟫_ℝ =
    ⟪u, realInverseAngular (taperSpectrum hχM hχ G)⟫_ℝ
  rw [← angularAdjoint_right, ← angularAdjoint_left]
  congr 1
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [taperSpectrum_ae hχM hχ F,taperSpectrum_ae hχM hχ G] with k hF hG
  change ⟪taperSpectrum hχM hχ F k,G k⟫_ℂ = ⟪F k,taperSpectrum hχM hχ G k⟫_ℂ
  simp only [RCLike.inner_apply',hF,hG,map_mul,Complex.conj_ofReal]
  ring

/-- On a Hermitian integrable spectrum this physical operator is the
literal taper in the angular Fourier convention. -/
theorem radialPhysicalTaper_inverseReal {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) {f : Space3 → ℂ} (hf : Integrable f)
    (h₂ : MemLp f 2 volume) (hs : ∀ k, conj (f (-k)) = f k) :
    ⇑(radialPhysicalTaper hχM hχ (realInverseAngular (h₂.toLp f))) =ᵐ[volume]
      inverseReal (fun k => (χ k : ℂ) * f k) := by
  let χf (k : Space3) := (χ k : ℂ) * f k
  have hχA : AEStronglyMeasurable (fun k => (χ k : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp hχM).aestronglyMeasurable
  have hle : ∀ k, ‖χf k‖ ≤ ‖f k‖ := fun k => by
    rw [show χf k = (χ k : ℂ) * f k from rfl,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (taper_complex_norm hχ k)
  have h1 : Integrable χf := hf.norm.mono' (hχA.mul hf.aestronglyMeasurable) (.of_forall hle)
  have h2 : MemLp χf 2 volume := h₂.mono (hχA.mul h₂.aestronglyMeasurable) (.of_forall hle)
  have he : taperSpectrum hχM hχ (h₂.toLp f) = h2.toLp χf := by
    apply Lp.ext
    filter_upwards [taperSpectrum_ae hχM hχ (h₂.toLp f),h₂.coeFn_toLp,h2.coeFn_toLp] with k h₁ h₂' h₃
    rw [h₁,h₂',h₃]
  change ⇑(realInverseAngular (taperSpectrum hχM hχ
    (angularAdjoint (realInverseAngular (h₂.toLp f))))) =ᵐ[volume] _
  rw [angularAdjoint_apply (realInverseAngular_symmetric_norm hf h₂ hs),he]
  exact realInverseAngular_toLp_ae h1 h2

end QG.Scalar.Geometry
