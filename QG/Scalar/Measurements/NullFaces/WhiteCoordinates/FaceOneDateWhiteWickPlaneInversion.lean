import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCauchyQuadratures
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Fourier inversion with the physical product-plane normalization. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped FourierTransform InnerProductSpace ContDiff SchwartzMap
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

private abbrev EuclideanPlane := WithLp 2 Plane

private theorem euclideanPlane_finrank : Module.finrank ℝ EuclideanPlane = 6 := by
  rw [(WithLp.linearEquiv 2 ℝ Plane).finrank_eq, Module.finrank_prod]
  norm_num [finrank_euclideanSpace]

private theorem whiteWickPlanePosition_eq_inverse (M : Plane → ℂ) (x : EuclideanPlane) :
    whiteWickPlanePosition M x.ofLp =
      ((2 * Real.pi : ℝ)^3)⁻¹ •
        (𝓕⁻ (M ∘ (WithLp.ofLp : EuclideanPlane → Plane))) ((2 * Real.pi)⁻¹ • x) := by
  have hvol : MeasurePreserving (MeasurableEquiv.toLp 2 Plane).symm
      (volume : Measure EuclideanPlane) whiteWickPlaneVolume :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Space3 Space3
  have hpos : 0 < (2 * Real.pi) := by positivity
  have he : (∫ p : Plane, cis (⟪p.1,x.ofLp.1⟫_ℝ + ⟪p.2,x.ofLp.2⟫_ℝ) * M p
      ∂whiteWickPlaneVolume) =
      (𝓕⁻ (M ∘ (WithLp.ofLp : EuclideanPlane → Plane))) ((2 * Real.pi)⁻¹ • x) := by
    rw [← hvol.integral_comp', Real.fourierInv_eq']
    apply integral_congr_ae (ae_of_all _ fun p => ?_)
    change cis (⟪p.ofLp.1,x.ofLp.1⟫_ℝ + ⟪p.ofLp.2,x.ofLp.2⟫_ℝ) * M p.ofLp =
      Complex.exp ((↑((2 * Real.pi) * ⟪p, (2 * Real.pi)⁻¹ • x⟫_ℝ) : ℂ) * Complex.I) • M p.ofLp
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, WithLp.prod_inner_apply]
    simp [cis, smul_eq_mul, mul_comm Complex.I]
  unfold whiteWickPlanePosition
  rw [he, Real.rpow_neg hpos.le]
  norm_num

/-- The two physical transforms cancel on a smooth compact-band component. -/
theorem whiteWickPlaneMomentum_position {M : Plane → ℂ} (hM : ContDiff ℝ ∞ M)
    (hMc : HasCompactSupport M) (q : Plane) :
    whiteWickPlaneMomentum (whiteWickPlanePosition M) q = M q := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Space3 Space3
  let ρ : ℝ := 2 * Real.pi
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let Mₑ : EuclideanPlane → ℂ := M ∘ e
  have hc : HasCompactSupport Mₑ := hMc.comp_homeomorph e.toHomeomorph
  let f := hc.toSchwartzMap (hM.comp e.contDiff)
  let qₑ : EuclideanPlane := WithLp.toLp 2 q
  let V (z : EuclideanPlane) := cis (-(ρ * ⟪z,qₑ⟫_ℝ)) * (𝓕⁻ f) z
  have hV : (∫ z, V z) = M q := by
    calc
      _ = (𝓕 (𝓕⁻ f)) qₑ := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq']
        apply integral_congr_ae
        exact ae_of_all _ fun z => by simp [V, ρ, cis, smul_eq_mul, mul_comm Complex.I]
      _ = M q := by rw [FourierTransform.fourier_fourierInv_eq]; rfl
  have hVol : MeasurePreserving (MeasurableEquiv.toLp 2 Plane).symm
      (volume : Measure EuclideanPlane) whiteWickPlaneVolume :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Space3 Space3
  have hNormalizer : (ρ ^ (-3 : ℝ)) = (ρ ^ 3)⁻¹ := by
    rw [Real.rpow_neg hρ.le]
    norm_num
  change (2 * Real.pi)^(-3 : ℝ) • (∫ x : Plane,
    cis (⟪x.1, (-q).1⟫_ℝ + ⟪x.2, (-q).2⟫_ℝ) * whiteWickPlanePosition M x
      ∂whiteWickPlaneVolume) = M q
  rw [← hVol.integral_comp', show (2 * Real.pi) ^ (-3 : ℝ) = (ρ ^ 3)⁻¹ from hNormalizer]
  have hTerm (x : EuclideanPlane) :
      cis (⟪x.ofLp.1, (-q).1⟫_ℝ + ⟪x.ofLp.2, (-q).2⟫_ℝ) *
        whiteWickPlanePosition M x.ofLp = (ρ ^ 3)⁻¹ • V (ρ⁻¹ • x) := by
    rw [whiteWickPlanePosition_eq_inverse]
    change cis (⟪x.ofLp.1, (-q).1⟫_ℝ + ⟪x.ofLp.2, (-q).2⟫_ℝ) *
        ((ρ ^ 3)⁻¹ • (𝓕⁻ (⇑f : EuclideanPlane → ℂ)) (ρ⁻¹ • x)) = _
    rw [← SchwartzMap.fourierInv_coe]
    have hPhase : -(ρ * ⟪ρ⁻¹ • x,qₑ⟫_ℝ) =
        ⟪x.ofLp.1, (-q).1⟫_ℝ + ⟪x.ofLp.2, (-q).2⟫_ℝ := by
      rw [real_inner_smul_left, ← mul_assoc ρ, mul_inv_cancel₀ hρ.ne', one_mul,
        WithLp.prod_inner_apply]
      simp only [qₑ, Prod.fst_neg, Prod.snd_neg, inner_neg_right, neg_add]
    change _ = (ρ ^ 3)⁻¹ • (cis (-(ρ * ⟪ρ⁻¹ • x,qₑ⟫_ℝ)) * (𝓕⁻ f) (ρ⁻¹ • x))
    rw [hPhase]
    simp only [Complex.real_smul]
    ring
  simp_rw [hTerm]
  change (ρ ^ 3)⁻¹ • (∫ x : EuclideanPlane, (ρ ^ 3)⁻¹ • V (ρ⁻¹ • x)) = M q
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume V hρ.le,
    euclideanPlane_finrank, smul_smul, smul_smul, hV]
  have hJac : (ρ ^ 3)⁻¹ * (ρ ^ 3)⁻¹ * ρ ^ 6 = 1 := by field_simp [hρ.ne']
  rw [hJac, one_smul]

theorem whiteWickPlanePosition_integrable {M : Plane → ℂ} (hM : ContDiff ℝ ∞ M)
    (hMc : HasCompactSupport M) : Integrable (whiteWickPlanePosition M) whiteWickPlaneVolume := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Space3 Space3
  let Mₑ : EuclideanPlane → ℂ := M ∘ e
  have hc : HasCompactSupport Mₑ := hMc.comp_homeomorph e.toHomeomorph
  let f := hc.toSchwartzMap (hM.comp e.contDiff)
  let mp := (MeasurableEquiv.toLp 2 Plane).symm
  have hVol : MeasurePreserving mp (volume : Measure EuclideanPlane) whiteWickPlaneVolume :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Space3 Space3
  refine (hVol.integrable_comp_emb mp.measurableEmbedding).1 ?_
  have hρ : 0 < 2 * Real.pi := by positivity
  have hint := (((𝓕⁻ f).integrable (μ := (volume : Measure EuclideanPlane))).comp_smul (inv_ne_zero hρ.ne')).smul
    (((2 * Real.pi : ℝ)^3)⁻¹)
  refine hint.congr (ae_of_all _ fun x => ?_)
  change ((2 * Real.pi : ℝ)^3)⁻¹ • (𝓕⁻ f) ((2 * Real.pi)⁻¹ • x) =
    whiteWickPlanePosition M x.ofLp
  rw [whiteWickPlanePosition_eq_inverse, SchwartzMap.fourierInv_coe]
  rfl

end QG.Scalar.Laboratory
