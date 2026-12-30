import QG.Scalar.Geometry.CalibrationNative.NativeGaussianMoments

/-! Quadratic bias of the supplied heat-corrected middle anti-Wick
operator on the normalized coherent diagonal. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace NNReal
namespace QG.Scalar.Geometry.NativeAntiWickBias
open ScalarModel NativeAntiWickCoherent NativeGaussianComparison NativeGaussianMoments
open private density_measurable gaussian_integrable_sq from QG.Scalar.Geometry.CalibrationNative.NativeGaussianMoments

/-- The coherent diagonal, expressed using the normalized Gaussian measure. -/
theorem antiWick_coherent_average {H : Hilbert} (F : Fock H 1) (P : DS.Modes)
    {S : MeshSpace P → ℝ} {ε : ℝ} {T : Op H}
    (hT : DS.antiWick F P (fun w => S (ε • label P w)) T) {f : Amp} (hf : Amplitude f) :
    (⟪F.D f F.o,T (F.D f F.o)⟫_ℂ).re = NativeGaussianComparison.average (gaussian P) ε S (ε • label P f) := by
  rw [antiWick_coherent_diagonal F P hT hf]
  unfold NativeGaussianComparison.average
  rw [gaussian, integral_withDensity_eq_integral_smul (density_measurable P)]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    simp only [label_vector, smul_add, add_comm (ε • ξ)]
    let b := S (ε • label P f + ε • ξ)
    change b * Real.exp (-‖ξ‖ ^ 2) / Real.pi ^ P.d =
      (Real.exp (-1 * ‖ξ‖ ^ 2) / Real.pi ^ P.d) * b
    rw [neg_one_mul, mul_comm b, div_mul_eq_mul_div]

/-- Here `C` is the prescribed contraction of `B`. The finite-stage
price is linear in the complex mesh dimension. -/
theorem middle_bias_le {H : Hilbert} (F : Fock H 1) (P : DS.Modes)
    (B C : MeshSpace P → ℝ) {L : ℝ≥0} {M ε : ℝ} {T : Op H}
    (hT : DS.antiWick F P (fun w => B (ε • label P w) - ε ^ 2 * C (ε • label P w)) T)
    (hB : Differentiable ℝ B) (hLip : LipschitzWith L (fderiv ℝ B))
    (hC : Continuous C) (hM : ∀ z, ‖C z‖ ≤ M) {f : Amp} (hf : Amplitude f) :
    ‖(⟪F.D f F.o,T (F.D f F.o)⟫_ℂ).re - B (ε • label P f)‖ ≤
      ε ^ 2 * ((L : ℝ) * P.d + M) := by
  rw [antiWick_coherent_average F P (S := fun z => B z - ε ^ 2 * C z) hT hf]
  have hAvg := heatCorrected_average_le (μ := gaussian P) B C hB hLip hC hM
    (gaussian_integrable_norm P) (gaussian_integrable_sq P) (gaussian_mean P) ε (ε • label P f)
  simpa only [gaussian_secondMoment, smul_eq_mul] using hAvg

/-- This prices the translated bias after the outer ladders have
been identified as the prescribed nonnegative weight. The integral
here runs over all physical translations. -/
theorem weighted_middle_bias_le {A E G : Space3 → ℝ} (hA : Integrable A) (hApos : ∀ x, 0 ≤ A x)
    {b : ℝ} (hE : Integrable (fun x => A x * E x)) (hG : Integrable (fun x => A x * G x))
    (hDiff : ∀ x, ‖E x - G x‖ ≤ b) :
    ‖(∫ x, A x * E x) - ∫ x, A x * G x‖ ≤ b * ∫ x, A x := by
  rw [← integral_sub hE hG]
  apply (norm_integral_le_integral_norm _).trans
  have hz (x : Space3) : ‖A x * E x - A x * G x‖ ≤ b * A x := by
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hApos x), mul_comm b]
    exact mul_le_mul_of_nonneg_left (hDiff x) (hApos x)
  exact (integral_mono (hE.sub hG).norm (hA.const_mul b) hz).trans_eq (integral_const_mul _ _)

end QG.Scalar.Geometry.NativeAntiWickBias
