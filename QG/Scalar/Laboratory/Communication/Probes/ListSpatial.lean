import QG.Scalar.Laboratory.Communication.Probes.ListControl

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Boson.Labels (transformSchwartz transformSchwartz_apply)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem center_tail (R : Smoothing) :
    ∃ D ≥ (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ r z : Space3,
      ‖labSplitCenterFactor R ρ r z‖ * (1 + ‖z‖)^5 ≤
        D * (max 1 ρ⁻¹)^5 * radialTail (ρ • z) := by
  let f := transformSchwartz R.u
  let S : Seminorm ℝ (SchwartzMap Space3 ℂ) := (Finset.Iic ((9, 0) : ℕ × ℕ)).sup
    (fun ij => SchwartzMap.seminorm ℝ ij.1 ij.2)
  let C : ℝ := 2 ^ 9 * S f
  have hC : 0 ≤ C := mul_nonneg (by positivity) (apply_nonneg S f)
  have hN : 0 < labSplitFourierNormalization := by
    unfold labSplitFourierNormalization
    positivity
  refine ⟨C / labSplitFourierNormalization, div_nonneg hC hN.le, ?_⟩
  intro ρ hρ r z
  have hSchwartz : ‖f (ρ • z)‖ * (1 + ‖ρ • z‖)^9 ≤ C := by
    rw [mul_comm]
    simpa only [C, S, norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (9, 0))
        (k := 9) (n := 0) le_rfl le_rfl f (ρ • z))
  have hDecay : ‖labSplitCenterFactor R ρ r z‖ * (1 + ‖ρ • z‖)^9 ≤
      C / labSplitFourierNormalization := by
    rw [labSplitCenterFactor, norm_mul, labSplitTranslationPhase_norm, one_mul,
      labSplitNormalizedProfile, ← transformSchwartz_apply, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hN.le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hSchwartz hN.le
  have hInv : ρ⁻¹ * ‖ρ • z‖ = ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  have hScale : 1 + ‖z‖ ≤ max 1 ρ⁻¹ * (1 + ‖ρ • z‖) := by
    rw [mul_add, mul_one, ← hInv]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [radialTail, ← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ (‖labSplitCenterFactor R ρ r z‖ * (max 1 ρ⁻¹ * (1 + ‖ρ • z‖))^5) *
        (1 + ‖ρ • z‖)^4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hScale 5) (norm_nonneg _))
        (by positivity)
    _ = (‖labSplitCenterFactor R ρ r z‖ * (1 + ‖ρ • z‖)^9) * (max 1 ρ⁻¹)^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hDecay (by positivity)

end QG.Scalar.Measurements.Laboratory
