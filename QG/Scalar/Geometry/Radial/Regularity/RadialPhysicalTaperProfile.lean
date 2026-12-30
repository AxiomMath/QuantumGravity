import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTaper
import QG.Scalar.Geometry.Radial.Regularity.RadialStrongProfileTime

/-! The literal multiplier commutes with the ordered physical free profiles. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical.BH.RegularFlow

open private realInverseAngular realInverseAngular_toLp_ae from QG.Scalar.Geometry.Dirichlet.Plancherel
open private radial_momentum_word_spectrum radial_gradient_word_spectrum
  radial_momentum_hermitian radial_gradient_hermitian radial_spatialWeight_preserves_hermitian
  radial_spatialWeight_product_field from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalFreeEnergy
open private radialMomentumSpectrum radialPositionGradientSpectrum
  from QG.Scalar.Geometry.Radial.Evolution.RadialFreeNormSymbol
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem taper_word (χ : Space3 → ℝ) (l : List Axis) (f : Space3 → ℂ) :
    spatialWeight l (fun k => (χ k : ℂ) * f k) =
      fun k => (χ k : ℂ) * spatialWeight l f k := by
  rw [show (fun k => (χ k : ℂ) * f k) = fun k => f k * (χ k : ℂ) from funext fun k => mul_comm _ _,
    radial_spatialWeight_product_field]
  exact funext fun k => mul_comm _ _

/-- For an even real taper, applying it in the completed phase and
then reading a physical slot is the same spatial L² taper of that slot. -/
theorem radial_raw_profile_taper {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) (hEven : ∀ k, χ (-k) = χ k)
    {y : Amp} (hy : SmoothEnergy y) (hχy : SmoothEnergy (weightedAmp y χ))
    (i : RadialEnergySlotSix) :
    radialRawProfileSixCLM i (coordinates 6 (weightedAmp y χ)) =
      radialPhysicalTaper hχM hχ (radialRawProfileSixCLM i (coordinates 6 y)) := by
  let z := weightedAmp y χ
  have hY := radial_raw_profile_six_clm_ae hy i
  have hZ := radial_raw_profile_six_clm_ae hχy i
  have hMate (k : Space3) (c : Component) : realMate z k c = (χ k : ℂ) * realMate y k c := by
    simp only [z,realMate,weightedAmp,Pi.smul_apply,Complex.real_smul,map_mul,
      Complex.conj_ofReal,hEven]
  have hMom (c : Component) : radialMomentumSpectrum z c =
      fun k => (χ k : ℂ) * radialMomentumSpectrum y c k := by
    funext k
    rw [radialMomentumSpectrum,radialMomentumSpectrum,hMate]
    change velocityFourierWeight k * ((χ k : ℂ) * y k c - (χ k : ℂ) * realMate y k c) = _
    ring
  have hGrad (c : Component) (j : Axis) : radialPositionGradientSpectrum z c j =
      fun k => (χ k : ℂ) * radialPositionGradientSpectrum y c j k := by
    funext k
    rw [radialPositionGradientSpectrum,radialPositionGradientSpectrum,hMate]
    change spatialWeight [j] positionFourierWeight k * ((χ k : ℂ) * y k c +
      (χ k : ℂ) * realMate y k c) = _
    ring
  have hTransfer (f : Space3 → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2 volume)
      (hS : ∀ k, conj (f (-k)) = f k)
      (hyF : rawRadialProfileSix y i = inverseReal f)
      (hzF : rawRadialProfileSix z i = inverseReal (fun k => (χ k : ℂ) * f k)) :
      radialRawProfileSixCLM i (coordinates 6 z) =
        radialPhysicalTaper hχM hχ (radialRawProfileSixCLM i (coordinates 6 y)) := by
    have he : radialRawProfileSixCLM i (coordinates 6 y) = realInverseAngular (h₂.toLp f) := by
      apply Lp.ext
      rw [hyF] at hY
      exact hY.trans (realInverseAngular_toLp_ae h₁ h₂).symm
    rw [he]
    apply Lp.ext
    rw [hzF] at hZ
    exact hZ.trans (radialPhysicalTaper_inverseReal hχM hχ h₁ h₂ hS).symm
  rcases i with ⟨⟨⟨n,l⟩,c⟩,j⟩
  cases j with
  | none =>
    obtain ⟨h₁,h₂,hYf⟩ := radial_momentum_word_spectrum hy c (List.ofFn l)
    obtain ⟨_,_,hZf⟩ := radial_momentum_word_spectrum hχy c (List.ofFn l)
    apply hTransfer _ h₁ h₂ (radial_spatialWeight_preserves_hermitian (radial_momentum_hermitian y c) _) hYf
    rw [hMom,taper_word] at hZf
    exact hZf
  | some j =>
    obtain ⟨h₁,h₂,hYf⟩ := radial_gradient_word_spectrum hy c (List.ofFn l) j
    obtain ⟨_,_,hZf⟩ := radial_gradient_word_spectrum hχy c (List.ofFn l) j
    apply hTransfer _ h₁ h₂ (radial_spatialWeight_preserves_hermitian (radial_gradient_hermitian y c j) _) hYf
    rw [hGrad,taper_word] at hZf
    exact hZf

end QG.Scalar.Geometry.Dirichlet
