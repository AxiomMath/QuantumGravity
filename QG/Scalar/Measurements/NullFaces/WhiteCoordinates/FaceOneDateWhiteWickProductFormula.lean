import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCauchyQuadratures
import QG.Boson.Labels.Fourier

/-! Product formula for the original two position masks. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate InnerProductSpace
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

open private cauchyNormalization cauchyNormalization_sq cauchyPhase
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCauchyQuadratures
open private wick_cis_add wick_cis_norm from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingPhase

theorem whiteWickCauchyMomentum_real (f : Test) (q : Space3) :
    whiteWickCauchyMomentum (fun x => (f x : ℂ)) q = transformSchwartz f q := by
  rw [transformSchwartz_apply]
  unfold whiteWickCauchyMomentum transform cauchyNormalization
  rw [Complex.real_smul]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [cauchyPhase, cis, real_inner_comm x q, mul_comm Complex.I]

/-- Modulation of a single mask translates precisely its Cauchy spectrum. -/
theorem whiteWickCauchyMomentum_modulate (f : Space3 → ℂ) (p q : Space3) :
    whiteWickCauchyMomentum (fun x => cis (⟪p,x⟫_ℝ) * f x) q =
      whiteWickCauchyMomentum f (q-p) := by
  unfold whiteWickCauchyMomentum
  congr 1
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [← mul_assoc, cauchyPhase, ← wick_cis_add]
  unfold cauchyPhase
  rw [inner_sub_right, real_inner_comm p x]
  congr 2
  ring

/-- The two original spatial masks produce a continuous superposition of
two modulated mask spectra, with product Lebesgue measure and exact normalization. -/
theorem whiteWickPlaneMomentum_mask_products (χ₁ χ₂ : Test) {M : Plane → ℂ}
    (hM : Integrable M whiteWickPlaneVolume) (q : Plane) :
    whiteWickPlaneMomentum (fun x =>
      (χ₁ x.1 : ℂ) * (χ₂ x.2 : ℂ) * whiteWickPlanePosition M x) q =
      (2 * Real.pi) ^ (-3 : ℝ) • ∫ p : Plane,
        M p * (transformSchwartz χ₁ (q.1 - p.1) * transformSchwartz χ₂ (q.2 - p.2))
          ∂whiteWickPlaneVolume := by
  let W (x p : Plane) :=
    cis (⟪x.1,(-q).1⟫_ℝ + ⟪x.2,(-q).2⟫_ℝ) *
      (cis (⟪p.1,x.1⟫_ℝ + ⟪p.2,x.2⟫_ℝ) * ((χ₁ x.1 : ℂ) * (χ₂ x.2 : ℂ))) * M p
  have hχ (χ : Test) : Integrable (fun x => (χ x : ℂ)) := by
    refine χ.integrable.norm.mono' (Complex.continuous_ofReal.comp χ.continuous).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by simp
  have hW : Integrable (Function.uncurry W) (whiteWickPlaneVolume.prod whiteWickPlaneVolume) := by
    have hP : Continuous (fun xp : Plane × Plane =>
        cis (⟪xp.1.1,(-q).1⟫_ℝ + ⟪xp.1.2,(-q).2⟫_ℝ) *
        (cis (⟪xp.2.1,xp.1.1⟫_ℝ + ⟪xp.2.2,xp.1.2⟫_ℝ) *
          ((χ₁ xp.1.1 : ℂ) * (χ₂ xp.1.2 : ℂ)))) := by
      unfold cis
      fun_prop
    refine ((((hχ χ₁).mul_prod (hχ χ₂)).mul_prod hM).norm).mono'
      (hP.aestronglyMeasurable.mul hM.aestronglyMeasurable.comp_snd) ?_
    exact ae_of_all _ fun xp => by simp [Function.uncurry, W, wick_cis_norm]
  have hSplit (x : Plane) :
      cis (⟪x.1,(-q).1⟫_ℝ + ⟪x.2,(-q).2⟫_ℝ) *
        ((χ₁ x.1 : ℂ) * (χ₂ x.2 : ℂ) * whiteWickPlanePosition M x) =
        cauchyNormalization ^ 2 • ∫ p, W x p ∂whiteWickPlaneVolume := by
    rw [pow_two, cauchyNormalization_sq]
    simp only [whiteWickPlanePosition, Complex.real_smul]
    simp only [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp [W]; ring)
  have hProd (p : Plane) :
      cauchyNormalization ^ 2 • (∫ x, W x p ∂whiteWickPlaneVolume) =
        M p * (transformSchwartz χ₁ (q.1-p.1) * transformSchwartz χ₂ (q.2-p.2)) := by
    let A (x : Space3) := cauchyPhase q.1 x * (cis (⟪p.1,x⟫_ℝ) * (χ₁ x : ℂ))
    let B (x : Space3) := cauchyPhase q.2 x * (cis (⟪p.2,x⟫_ℝ) * (χ₂ x : ℂ))
    have hEq : (fun x => W x p) = fun x => M p * (A x.1 * B x.2) := by
      funext x
      simp only [W, A, B, cauchyPhase, Prod.fst_neg, Prod.snd_neg, inner_neg_right, wick_cis_add]
      ring
    rw [hEq, integral_const_mul, integral_prod_mul]
    rw [← whiteWickCauchyMomentum_real, ← whiteWickCauchyMomentum_real,
      ← whiteWickCauchyMomentum_modulate, ← whiteWickCauchyMomentum_modulate]
    change _ = M p * ((cauchyNormalization • ∫ x, A x) * (cauchyNormalization • ∫ x, B x))
    simp only [Complex.real_smul]
    push_cast
    ring
  change (2 * Real.pi) ^ (-3 : ℝ) • (∫ x : Plane,
    cis (⟪x.1,(-q).1⟫_ℝ + ⟪x.2,(-q).2⟫_ℝ) *
      ((χ₁ x.1 : ℂ) * (χ₂ x.2 : ℂ) * whiteWickPlanePosition M x) ∂whiteWickPlaneVolume) = _
  simp_rw [hSplit]
  rw [integral_smul, integral_integral_swap hW]
  congr 1
  rw [← integral_smul]
  exact integral_congr_ae (ae_of_all _ hProd)

end QG.Scalar.Laboratory
