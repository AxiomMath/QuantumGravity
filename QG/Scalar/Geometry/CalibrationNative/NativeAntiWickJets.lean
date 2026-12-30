import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickBias
import QG.Scalar.Geometry.CalibrationNative.NativeGaussianHigherJets

/-! Coefficient derivatives of the supplied middle anti-Wick expectation. -/

noncomputable section
open scoped ContDiff InnerProductSpace NNReal
namespace QG.Scalar.Geometry.NativeAntiWickJets
open ScalarModel NativeAntiWickCoherent NativeAntiWickBias NativeGaussianMoments NativeGaussianHigherJets
open private vector_valid from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
open private gaussian_integrable_sq from QG.Scalar.Geometry.CalibrationNative.NativeGaussianMoments

/-- At coefficient point `z`, the normalized coherent vector is centered
at the amplitude with unscaled coordinates `ε⁻¹ • z`. -/
def middleExpectation {H : Hilbert} (F : Fock H 1) (P : DS.Modes) (T : Op H)
    (ε : ℝ) (z : MeshSpace P) : ℝ :=
  let u := F.D (P.vector (ε⁻¹ • z)) F.o
  (⟪u, T u⟫_ℂ).re

/-- The fixed-mesh estimate for the actual coherent diagonal with uniform
coefficient derivative bounds on the prescribed symbol and correction. -/
theorem middle_iteratedFDeriv_bias_le {H : Hilbert} (F : Fock H 1) (P : DS.Modes)
    (B C : MeshSpace P → ℝ) {M : ℕ → ℝ≥0} {N : ℕ → ℝ} {ε : ℝ} (hε : ε ≠ 0) {T : Op H}
    (hT : DS.antiWick F P (fun w => B (ε • label P w) - ε ^ 2 * C (ε • label P w)) T)
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hM : ∀ k z, ‖iteratedFDeriv ℝ k B z‖ ≤ M k)
    (hN : ∀ k z, ‖iteratedFDeriv ℝ k C z‖ ≤ N k) (k : ℕ) (z : MeshSpace P) :
    ContDiff ℝ ∞ (middleExpectation F P T ε) ∧
      ‖iteratedFDeriv ℝ k (fun w => middleExpectation F P T ε w - B w) z‖ ≤
        ε ^ 2 * ((M (k + 2) : ℝ) * P.d + N k) := by
  have hValue : middleExpectation F P T ε =
      NativeGaussianComparison.average (gaussian P) ε (fun w => B w - ε ^ 2 * C w) := by
    funext w
    unfold middleExpectation
    rw [antiWick_coherent_average F P (S := fun z => B z - ε ^ 2 * C z) hT (vector_valid P _),
      label_vector, smul_smul,
      mul_inv_cancel₀ hε, one_smul]
  rw [hValue]
  simpa only [gaussian_secondMoment, smul_eq_mul] using
    heatCorrected_average_iteratedFDeriv_le B C hB hC hM hN (gaussian_integrable_norm P)
      (gaussian_integrable_sq P) (gaussian_mean P) ε k z

end QG.Scalar.Geometry.NativeAntiWickJets
