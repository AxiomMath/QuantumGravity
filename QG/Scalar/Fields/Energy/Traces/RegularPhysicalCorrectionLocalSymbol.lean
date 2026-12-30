import QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrectionVectorBound
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearCorrection
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularShift

/-! The complementary derivative as a single label in the correction middle. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open NativeAntiWickCoherent (MeshSpace)
open PhysicalCorrectionLabelProduct PhysicalCorrectionVectorCoherent

open private regularEnergyRepresent regularEnergyRepresent_inner
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularShift

private def correctionRiesz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem correctionRiesz_norm {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (G : E →L[ℝ] ℝ) :
    ‖correctionRiesz G‖ = ‖G‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map G

private theorem correctionLabel_real_inner (u v : OneParticleLabel) :
    ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  rw [L2.inner_def, L2.inner_def]
  change (∫ p, ⟪u p, v p⟫_ℝ ∂(Removal.dm 1)) =
    RCLike.re (K := ℂ) (∫ p, ⟪u p, v p⟫_ℂ ∂(Removal.dm 1))
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) u v)]
  rfl

variable {H : Hilbert}

/-- The real derivative in the complementary direction determines a
unique label in the original momentum and spin measure. The factor
one half converts the real derivative into the two ordered terms. -/
def regularPhysicalCorrectionGradient (U : OneParticleLabel → ℝ)
    (Q : OneParticleLabel →L[ℝ] OneParticleLabel) (v : OneParticleLabel) : OneParticleLabel :=
  (2 : ℝ)⁻¹ • correctionRiesz ((fderiv ℝ U v).comp Q)

theorem regularPhysicalCorrectionGradient_pair (U : OneParticleLabel → ℝ)
    (Q : OneParticleLabel →L[ℝ] OneParticleLabel) (v w : OneParticleLabel) :
    2 * (⟪regularPhysicalCorrectionGradient U Q v, w⟫_ℂ).re = fderiv ℝ U v (Q w) := by
  rw [← correctionLabel_real_inner, regularPhysicalCorrectionGradient, real_inner_smul_left]
  change 2 * ((2 : ℝ)⁻¹ * ⟪regularEnergyRepresent ((fderiv ℝ U v).comp Q), w⟫_ℝ) = _
  rw [regularEnergyRepresent_inner, ContinuousLinearMap.comp_apply]
  ring

theorem regularPhysicalCorrectionGradient_norm_le (U : OneParticleLabel → ℝ)
    (Q : OneParticleLabel →L[ℝ] OneParticleLabel) (v : OneParticleLabel) :
    ‖regularPhysicalCorrectionGradient U Q v‖ ≤ (‖fderiv ℝ U v‖ * ‖Q‖) / 2 := by
  rw [regularPhysicalCorrectionGradient, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹), correctionRiesz_norm, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)

/-- The two symbols in the physical correction middle are the value of
the local extension and its complementary one-label derivative. The
support condition only concerns their common finite coherent plane.
Both operator prices use its pointwise bounds. -/
theorem regularPhysicalCorrection_local_middle
    (F : Sectors H) (P : DS.Modes) (U : OneParticleLabel → ℝ)
    (ι : MeshSpace P →L[ℝ] OneParticleLabel)
    (π : OneParticleLabel →L[ℝ] MeshSpace P)
    (Q : OneParticleLabel →L[ℝ] OneParticleLabel)
    (hU : ContDiff ℝ 1 U) {K : Set (MeshSpace P)} (hK : IsCompact K)
    (hZero : ∀ z ∉ K, U =ᶠ[𝓝 (ι z)] (0 : OneParticleLabel → ℝ))
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀)
    (hValue : ∀ z, |U (ι z)| ≤ C₀)
    (hSlope : ∀ z, ‖fderiv ℝ U (ι z)‖ ≤ C₁) :
    let f (z : MeshSpace P) := U (ι z)
    let g (z : MeshSpace P) := regularPhysicalCorrectionGradient U Q (ι z)
    ∃ (M : Op H) (hg : Integrable g),
      M = NativeAntiWickOperator.operator (F.fock 1) P f
        (hU.continuous.comp ι.continuous) (HasCompactSupport.intro hK fun z hz =>
          (hZero z hz).eq_of_nhds) ∧
      IsSelfAdjoint M ∧ ‖M‖ ≤ C₀ ∧
      ‖vectorIntegral F P g hg‖ ≤ C₁ * ‖Q‖ / 2 ∧
      ∀ v : OneParticleLabel,
        regularEnergyCorrectionLocalJet U (ι.comp π) (ι.comp π + Q) v =
          f (π v) + 2 * (⟪g (π v), v⟫_ℂ).re := by
  intro f g
  have hfc : Continuous f := hU.continuous.comp ι.continuous
  have hfK : HasCompactSupport f := HasCompactSupport.intro hK fun z hz =>
    (hZero z hz).eq_of_nhds
  have hD : Continuous (fderiv ℝ U) := hU.continuous_fderiv (by decide)
  have hgc : Continuous g := by
    unfold g regularPhysicalCorrectionGradient
    apply (continuous_const (y := (2 : ℝ)⁻¹)).smul
    apply correctionRiesz.continuous.comp
    exact (ContinuousLinearMap.compL ℝ OneParticleLabel OneParticleLabel ℝ).continuous₂.comp
      ((hD.comp ι.continuous).prodMk continuous_const)
  have hgK : HasCompactSupport g := HasCompactSupport.intro hK fun z hz => by
    have he : fderiv ℝ U (ι z) = fderiv ℝ (0 : OneParticleLabel → ℝ) (ι z) :=
      (hZero z hz).fderiv_eq
    rw [show fderiv ℝ (0 : OneParticleLabel → ℝ) (ι z) = 0 by simp] at he
    simp [g, regularPhysicalCorrectionGradient, he]
  have hg : Integrable g volume := hgc.integrable_of_hasCompactSupport hgK
  let M := NativeAntiWickOperator.operator (F.fock 1) P f hfc hfK
  have hSelf : IsSelfAdjoint M := regularCoherentIntegral_selfAdjoint _ _ _
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hSlope 0)
  refine ⟨M, hg, rfl, hSelf, NativeAntiWickOperator.operator_norm_le_sup (F.fock 1) P
    hfc hfK hC₀ hValue,
    regularPhysicalCorrection_vectorIntegral_norm_le F P hg (by positivity) ?_, ?_⟩
  · intro z
    exact (regularPhysicalCorrectionGradient_norm_le U Q (ι z)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hSlope z) (norm_nonneg _))
        (by norm_num))
  · intro v
    rw [regularEnergyCorrectionLocalJet, add_sub_cancel_left]
    change f (π v) + fderiv ℝ U (ι (π v)) (Q v) = _
    rw [← regularPhysicalCorrectionGradient_pair U Q (ι (π v)) v]

end QG.Scalar.Fields
