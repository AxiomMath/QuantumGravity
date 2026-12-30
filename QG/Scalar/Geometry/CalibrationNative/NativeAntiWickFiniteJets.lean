import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickBias
import QG.Scalar.Geometry.CalibrationNative.NativeGaussianFiniteJets

/-! Gaussian bias on a fixed mesh with the finite derivative budget
used in the stage selection. -/

noncomputable section
open scoped ContDiff InnerProductSpace NNReal
namespace QG.Scalar.Geometry.NativeAntiWickJets
open ScalarModel NativeAntiWickCoherent NativeAntiWickBias NativeGaussianMoments
open private vector_valid from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
open private gaussian_integrable_sq from QG.Scalar.Geometry.CalibrationNative.NativeGaussianMoments

/-- The exact coherent diagonal needs only (k+2) symbol derivatives
and (k) correction derivatives for the order-(k) price. -/
theorem middle_iteratedFDeriv_bias_le_finite {H : Hilbert} (F : Fock H 1) (P : DS.Modes)
    (k : ℕ) (B C : MeshSpace P → ℝ) {M : ℕ → ℝ≥0} {N : ℕ → ℝ} {ε : ℝ}
    (hε : ε ≠ 0) {T : Op H}
    (hT : DS.antiWick F P (fun w => B (ε • label P w) - ε ^ 2 * C (ε • label P w)) T)
    (hB : ContDiff ℝ (k + 2 : ℕ) B) (hC : ContDiff ℝ k C)
    (hM : ∀ i ≤ k + 2, ∀ z, ‖iteratedFDeriv ℝ i B z‖ ≤ M i)
    (hN : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i C z‖ ≤ N i) (z : MeshSpace P) :
    let Q (w : MeshSpace P) :=
      let u := F.D (P.vector (ε⁻¹ • w)) F.o
      (⟪u, T u⟫_ℂ).re
    ContDiff ℝ k Q ∧
      ‖iteratedFDeriv ℝ k (Q - B) z‖ ≤ ε ^ 2 * ((M (k + 2) : ℝ) * P.d + N k) := by
  let Q (w : MeshSpace P) :=
    let u := F.D (P.vector (ε⁻¹ • w)) F.o
    (⟪u, T u⟫_ℂ).re
  change ContDiff ℝ k Q ∧ ‖iteratedFDeriv ℝ k (fun w => Q w - B w) z‖ ≤ _
  have hValue : Q =
      NativeGaussianComparison.average (gaussian P) ε (fun w => B w - ε ^ 2 * C w) := by
    funext w
    unfold Q
    rw [antiWick_coherent_average F P (S := fun z => B z - ε ^ 2 * C z) hT (vector_valid P _),
      label_vector, smul_smul, mul_inv_cancel₀ hε, one_smul]
  rw [hValue]
  simpa only [gaussian_secondMoment, smul_eq_mul] using
    NativeGaussianFiniteJets.heatCorrected_average_iteratedFDeriv_le k B C hB hC hM hN
      (gaussian_integrable_norm P) (gaussian_integrable_sq P) (gaussian_mean P) ε z

end QG.Scalar.Geometry.NativeAntiWickJets
