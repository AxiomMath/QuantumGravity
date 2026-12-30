import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPlanePosition
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickDifferential

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff InnerProductSpace Topology
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

open private wickPairing wickPairing_apply from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPlaneFourier
open private wick_cis_norm from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingPhase

/-- The momentum polynomial appearing in the evaluated position derivative. -/
def whiteWickPositionPolynomial {j : ℕ} (v : Fin j → Plane) (q : Plane) : ℂ :=
  ∏ i, (wickPairing q (v i) : ℂ)

private def wickPositionPairing : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (-(2*Real.pi)⁻¹ : ℝ) • wickPairing

private theorem wickPositionPairing_apply (q x : Plane) :
    wickPositionPairing q x = (-(2*Real.pi)⁻¹ : ℝ) * wickPairing q x := rfl

private theorem wickPosition_eq_bilinearFourier (M : Plane → ℂ) :
    whiteWickPlanePosition M = ((2*Real.pi)^(-3 : ℝ) : ℝ) •
      VectorFourier.fourierIntegral Real.fourierChar whiteWickPlaneVolume wickPositionPairing.toLinearMap₁₂ M := by
  funext x
  rw [whiteWickPlanePosition, Pi.smul_apply,
    Real.vector_fourierIntegral_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  dsimp only
  rw [smul_eq_mul]
  change cis (⟪q.1,x.1⟫_ℝ + ⟪q.2,x.2⟫_ℝ) * M q =
    Complex.exp (↑(-2*Real.pi * wickPositionPairing q x) * Complex.I) * M q
  rw [wickPositionPairing_apply, wickPairing_apply, cis]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem wickPosition_moment_integrable {M : Plane → ℂ} (hM : Continuous M)
    (hc : HasCompactSupport M) (j : ℕ) :
    Integrable (fun q : Plane => ‖q‖^j * ‖M q‖) whiteWickPlaneVolume :=
  ((continuous_norm.pow _).mul hM.norm).integrable_of_hasCompactSupport hc.norm.mul_left

theorem whiteWickPlanePosition_contDiff {M : Plane → ℂ} (hM : Continuous M)
    (hc : HasCompactSupport M) : ContDiff ℝ ∞ (whiteWickPlanePosition M) := by
  rw [wickPosition_eq_bilinearFourier]
  exact (VectorFourier.contDiff_fourierIntegral (N := ⊤) wickPositionPairing
    (fun j _ => wickPosition_moment_integrable hM hc j)).const_smul ((2*Real.pi)^(-3 : ℝ) : ℝ)

/-- All position derivatives retain the original potential. In direction
word v, insert the polynomial in the original momentum integral. -/
theorem whiteWickPlanePosition_fderiv_apply {M : Plane → ℂ} (hM : Continuous M)
    (hc : HasCompactSupport M) (j : ℕ) (x : Plane) (v : Fin j → Plane) :
    iteratedFDeriv ℝ j (whiteWickPlanePosition M) x v =
      Complex.I ^ j * whiteWickPlanePosition (fun q => whiteWickPositionPolynomial v q * M q) x := by
  let T :=
    VectorFourier.fourierIntegral Real.fourierChar whiteWickPlaneVolume wickPositionPairing.toLinearMap₁₂ M
  have hT := VectorFourier.contDiff_fourierIntegral (N := ⊤) wickPositionPairing
    (fun l _ => wickPosition_moment_integrable hM hc l)
  have he := congrArg (fun f : Plane → Plane [×j]→L[ℝ] ℂ => f x v)
    (VectorFourier.iteratedFDeriv_fourierIntegral (N := ⊤) wickPositionPairing
      (fun l _ => wickPosition_moment_integrable hM hc l)
      hM.aestronglyMeasurable (n := j) le_top)
  have hi : Integrable (fun q => VectorFourier.fourierPowSMulRight wickPositionPairing M q j)
      whiteWickPlaneVolume :=
    VectorFourier.integrable_fourierPowSMulRight _ (wickPosition_moment_integrable hM hc j)
      hM.aestronglyMeasurable
  have hFactor (q : Plane) :
      VectorFourier.fourierPowSMulRight wickPositionPairing M q j v =
        Complex.I^j * (whiteWickPositionPolynomial v q * M q) := by
    rw [VectorFourier.fourierPowSMulRight_apply]
    simp only [wickPositionPairing_apply, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_prod, whiteWickPositionPolynomial]
    have hScalar : (-(2 * (Real.pi : ℂ) * Complex.I)) *
        ((↑(-(2*Real.pi)⁻¹ : ℝ)) : ℂ) = Complex.I := by
      push_cast
      field_simp [Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    calc
      _ = ((-(2 * (Real.pi : ℂ) * Complex.I)) * ((↑(-(2*Real.pi)⁻¹ : ℝ)) : ℂ))^j *
          ((∏ i, (wickPairing q (v i) : ℂ)) * M q) := by rw [mul_pow]; ring
      _ = _ := by rw [hScalar]
  change iteratedFDeriv ℝ j T x v =
    (VectorFourier.fourierIntegral Real.fourierChar whiteWickPlaneVolume
      wickPositionPairing.toLinearMap₁₂ (fun q => VectorFourier.fourierPowSMulRight wickPositionPairing M q j) x) v at he
  rw [Real.fourierIntegral_continuousMultilinearMap_apply' hi] at he
  simp_rw [hFactor] at he
  rw [wickPosition_eq_bilinearFourier M,
    wickPosition_eq_bilinearFourier (fun q => whiteWickPositionPolynomial v q * M q)]
  change iteratedFDeriv ℝ j (fun z => ((2*Real.pi)^(-3 : ℝ) : ℝ) • T z) x v = _
  rw [iteratedFDeriv_const_smul_apply' (hT.contDiffAt.of_le (by simp)), smul_apply, he]
  simp only [VectorFourier.fourierIntegral, Pi.smul_apply, Circle.smul_def, smul_eq_mul, Complex.real_smul]
  simp_rw [mul_left_comm _ (Complex.I ^ j)]
  rw [integral_const_mul]
  ring

theorem whiteWickSumInput_continuous {M : Plane → ℂ} (hM : Continuous M) (s : ℝ)
    {g : Space3 → ℂ} (hg : Integrable g volume) : Continuous (whiteWickSumInput s M g) := by
  unfold whiteWickSumInput
  refine hM.mul (continuous_of_dominated (bound := fun z => ‖g z‖) ?_ ?_ hg.norm ?_)
  · intro q
    have h : Continuous (fun z : Space3 => cis (-⟪q.1+q.2,s • z⟫_ℝ)) := by unfold cis; fun_prop
    exact h.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · intro q
    exact ae_of_all _ fun z => by simp [wick_cis_norm]
  · refine ae_of_all _ fun z => ?_
    unfold cis
    fun_prop

theorem whiteWickSumInput_hasCompactSupport {M : Plane → ℂ} (hM : HasCompactSupport M) (s : ℝ)
    (g : Space3 → ℂ) : HasCompactSupport (whiteWickSumInput s M g) := hM.mul_right

/-- The original compact incoming lift remains inside the oscillatory integral
after evaluating a full mixed position derivative. -/
theorem whiteWickPlanePosition_sumInput_fderiv {M : Plane → ℂ} (hM : Continuous M)
    (hc : HasCompactSupport M) (s : ℝ) {g : Space3 → ℂ} (hg : Integrable g volume)
    (j : ℕ) (x : Plane) (v : Fin j → Plane) :
    iteratedFDeriv ℝ j (whiteWickPlanePosition (whiteWickSumInput s M g)) x v =
      Complex.I^j *
        whiteWickPlanePosition (whiteWickSumInput s (fun q => whiteWickPositionPolynomial v q * M q) g) x := by
  rw [whiteWickPlanePosition_fderiv_apply (whiteWickSumInput_continuous hM s hg)
    (whiteWickSumInput_hasCompactSupport hc s g)]
  congr 2
  funext q
  simp only [whiteWickSumInput, mul_assoc]

end QG.Scalar.Laboratory
