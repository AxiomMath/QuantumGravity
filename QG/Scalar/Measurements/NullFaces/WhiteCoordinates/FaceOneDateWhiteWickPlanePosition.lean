import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPlaneFourier
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingInput

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff InnerProductSpace
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

open private wickPairing from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPlaneFourier
open private wick_cis_add wick_cis_norm from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingPhase

/-- Both physical inverse transforms before either compact position cut. -/
def whiteWickPlanePosition (M : Plane → ℂ) (x : Plane) : ℂ :=
  ((2 * Real.pi) ^ (-3 : ℝ) : ℝ) •
    ∫ q : Plane, cis (⟪q.1,x.1⟫_ℝ + ⟪q.2,x.2⟫_ℝ) * M q ∂whiteWickPlaneVolume

/-- Compare the physical phase to the Mathlib convention on the same
Lebesgue plane. Both outgoing frequencies are rescaled by the same factor. -/
theorem whiteWickPlanePosition_eq_fourier (M : Plane → ℂ) (x : Plane) :
    whiteWickPlanePosition M x = ((2 * Real.pi) ^ (-3 : ℝ) : ℝ) •
      whiteWickPlaneFourier M ((-(2*Real.pi)⁻¹) • x) := by
  rw [whiteWickPlanePosition, whiteWickPlaneFourier_apply]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  change cis _ * M q =
    Real.fourierChar (-(⟪q.1, (-(2*Real.pi)⁻¹) • x.1⟫_ℝ +
      ⟪q.2, (-(2*Real.pi)⁻¹) • x.2⟫_ℝ)) • M q
  rw [Circle.smul_def, Real.fourierChar_apply, cis]
  simp only [smul_eq_mul, real_inner_smul_right]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

/-- The same signed physical position of the original lift enters both phases.
The full two-position identity holds with an integrable symbol and lift. -/
theorem whiteWickPlanePosition_sumInput (s : ℝ) (M : Plane → ℂ) {g : Space3 → ℂ}
    (hg : Integrable g) (hM : Integrable M whiteWickPlaneVolume) (x : Plane) :
    whiteWickPlanePosition (whiteWickSumInput s M g) x =
      ∫ z, whiteWickPlanePosition M (x.1-s • z, x.2-s • z) * g z := by
  let F (q : Plane) (z : Space3) :=
    cis (⟪q.1,x.1⟫_ℝ + ⟪q.2,x.2⟫_ℝ) * M q * (cis (-⟪q.1+q.2,s • z⟫_ℝ) * g z)
  have hA : Continuous (fun q : Plane => cis (⟪q.1,x.1⟫_ℝ + ⟪q.2,x.2⟫_ℝ)) := by
    unfold cis
    fun_prop
  have hB : Continuous (fun r : Plane × Space3 => cis (-⟪r.1.1+r.1.2,s • r.2⟫_ℝ)) := by
    unfold cis
    fun_prop
  have hF : Integrable (fun r : Plane × Space3 => F r.1 r.2)
      (whiteWickPlaneVolume.prod volume) := by
    apply (hM.norm.mul_prod hg.norm).mono'
    · exact (hA.aestronglyMeasurable.comp_fst.mul hM.aestronglyMeasurable.comp_fst).mul
        (hB.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
    · exact ae_of_all _ fun r => le_of_eq (by simp [F, wick_cis_norm])
  have hRead (q : Plane) :
      cis (⟪q.1,x.1⟫_ℝ + ⟪q.2,x.2⟫_ℝ) * whiteWickSumInput s M g q = ∫ z, F q z := by
    simp only [whiteWickSumInput, F, integral_const_mul, mul_assoc]
  rw [whiteWickPlanePosition]
  simp_rw [hRead]
  rw [integral_integral_swap hF, ← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [whiteWickPlanePosition, Complex.real_smul, Complex.real_smul, mul_assoc,
    ← integral_mul_const, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  have hphase :
      ⟪q.1,x.1⟫_ℝ + ⟪q.2,x.2⟫_ℝ + -⟪q.1+q.2,s • z⟫_ℝ =
        ⟪q.1,x.1-s • z⟫_ℝ + ⟪q.2,x.2-s • z⟫_ℝ := by
    simp only [inner_add_left, inner_sub_right]
    ring
  have he := congrArg cis hphase
  rw [wick_cis_add] at he
  simp only [F]
  rw [← he]
  ring

/-- Joint Cartesian integrations by parts, including when either phase
offset vanishes and its chosen derivative order is zero. -/
theorem whiteWickPlanePosition_mul_pow_le (M : Plane → ℂ) (hM : ContDiff ℝ ∞ M)
    (n m : ℕ) (hI : ∀ j ≤ n+m, Integrable (iteratedFDeriv ℝ j M) whiteWickPlaneVolume)
    (x : Plane) :
    ‖x.1‖^n * ‖x.2‖^m * ‖whiteWickPlanePosition M x‖ ≤
      (2*Real.pi)^(-3 : ℝ) * ∫ q : Plane, ‖iteratedFDeriv ℝ (n+m) M q‖ ∂whiteWickPlaneVolume := by
  have hπ : 0 < 2*Real.pi := by positivity
  let y : Plane := (-(2*Real.pi)⁻¹) • x
  have hnorm (z : Space3) : (2*Real.pi) * ‖(-(2*Real.pi)⁻¹) • z‖ = ‖z‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hπ.le), ← mul_assoc,
      mul_inv_cancel₀ hπ.ne', one_mul]
  have h := whiteWickPlaneFourier_mul_pow_le M hM n m hI y
  change (2*Real.pi * ‖(-(2*Real.pi)⁻¹) • x.1‖)^n *
    (2*Real.pi * ‖(-(2*Real.pi)⁻¹) • x.2‖)^m * ‖whiteWickPlaneFourier M y‖ ≤ _ at h
  simp only [hnorm] at h
  rw [whiteWickPlanePosition_eq_fourier, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hπ.le _)]
  change ‖x.1‖^n * ‖x.2‖^m * ((2*Real.pi)^(-3 : ℝ) * ‖whiteWickPlaneFourier M y‖) ≤ _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hπ.le _)

/-- Forward transform with the physical normalization used by the
one-position Cauchy maps on each leg. -/
def whiteWickPlaneMomentum (f : Plane → ℂ) (q : Plane) : ℂ :=
  whiteWickPlanePosition f (-q)

theorem whiteWickPlaneMomentum_mul_pow_le (f : Plane → ℂ) (hf : ContDiff ℝ ∞ f)
    (n m : ℕ) (hI : ∀ j ≤ n+m, Integrable (iteratedFDeriv ℝ j f) whiteWickPlaneVolume)
    (q : Plane) :
    ‖q.1‖^n * ‖q.2‖^m * ‖whiteWickPlaneMomentum f q‖ ≤
      ∫ x : Plane, ‖iteratedFDeriv ℝ (n+m) f x‖ ∂whiteWickPlaneVolume := by
  have h := whiteWickPlanePosition_mul_pow_le f hf n m hI (-q)
  simp only [Prod.fst_neg, Prod.snd_neg, norm_neg] at h
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  exact h.trans (mul_le_of_le_one_left (integral_nonneg (fun _ => norm_nonneg _))
    (Real.rpow_le_one_of_one_le_of_nonpos hπ (by norm_num)))

theorem whiteWickPlaneMomentum_continuous (f : Plane → ℂ)
    (hf : Integrable f whiteWickPlaneVolume) : Continuous (whiteWickPlaneMomentum f) := by
  have h : Continuous (whiteWickPlaneFourier f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact (show Continuous (fun q : Plane × Plane => wickPairing q.1 q.2) from
        wickPairing.continuous₂)) hf
  have he : whiteWickPlaneMomentum f = fun q => (2*Real.pi)^(-3 : ℝ) •
      whiteWickPlaneFourier f ((-(2*Real.pi)⁻¹) • (-q)) :=
    funext fun q => whiteWickPlanePosition_eq_fourier f (-q)
  rw [he]
  have hscale : Continuous (fun q : Plane => (-(2*Real.pi)⁻¹ : ℝ) • (-q)) :=
    (continuous_neg : Continuous (fun q : Plane => -q)).const_smul (-(2*Real.pi)⁻¹ : ℝ)
  exact (h.comp hscale).const_smul ((2*Real.pi)^(-3 : ℝ))

end QG.Scalar.Laboratory
