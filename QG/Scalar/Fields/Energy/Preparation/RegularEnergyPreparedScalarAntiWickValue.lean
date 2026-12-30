import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWick
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The physical middle bias for the compact selected scalar symbol. -/

noncomputable section
open scoped InnerProductSpace ContDiff NNReal

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open NativeAntiWickCoherent NativeAntiWickBias

set_option maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem compact_modes_bias_constants (P : DS.Modes) (b : MeshSpace P → ℝ)
    (hb : ContDiff ℝ 2 b) (hbc : HasCompactSupport b) :
    ∃ (L : ℝ≥0) (M : ℝ), LipschitzWith L (fderiv ℝ b) ∧
      Continuous (regularModeLaplacian P b) ∧ ∀ z, ‖regularModeLaplacian P b z‖ ≤ M := by
  have hB₁ : ContDiff ℝ 1 (fderiv ℝ b) := hb.fderiv_right (by norm_num)
  have hC₁ : HasCompactSupport (fderiv ℝ b) := hbc.fderiv ℝ
  obtain ⟨L,hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hC₁ hB₁ one_ne_zero
  have hL : Continuous (regularModeLaplacian P b) := by
    apply (regularModeLaplacian_contDiff (k := 0) P ?_).continuous
    rw [Nat.cast_zero, zero_add]
    exact hb
  obtain ⟨M,hM⟩ := (regularModeLaplacian_hasCompactSupport P hbc).exists_bound_of_continuous hL
  exact ⟨L,M,hLip,hL,hM⟩

/-- The physical quadratic bias applies to the actual coherent middle. The bounded
derivative constants exist already for a compact C² symbol. -/
theorem regularCoherentIntegral_compact_middle_bias {H : Hilbert}
    (S : Sectors H) (P : DS.Modes) {scale : ℝ} (hscale : scale ≠ 0)
    (b : MeshSpace P → ℝ) (hb : ContDiff ℝ 2 b) (hbc : HasCompactSupport b) :
    let T := regularCoherentIntegral S P _ (regularFitLocalSymbol_integrable P hscale hb hbc)
    ∃ (L : ℝ≥0) (M : ℝ),
      LipschitzWith L (fderiv ℝ b) ∧ (∀ z, ‖regularModeLaplacian P b z‖ ≤ M) ∧
      ∀ f, Amplitude f →
        ‖(⟪(S.fock 1).D f (S.fock 1).o,T ((S.fock 1).D f (S.fock 1).o)⟫_ℂ).re -
          b (scale⁻¹ • label P f)‖ ≤ (scale⁻¹) ^ 2 * ((L : ℝ) * P.d + M) := by
  intro T
  obtain ⟨L,M,hLip,hL,hM⟩ := compact_modes_bias_constants P b hb hbc
  have hT := regularCoherentIntegral_antiWick S P scale b
    (regularFitLocalSymbol_integrable P hscale hb hbc)
  refine ⟨L,M,hLip,hM,fun f hf => ?_⟩
  exact middle_bias_le (S.fock 1) P b (regularModeLaplacian P b)
    (L := L) (M := M) (ε := scale⁻¹) (T := T) hT (hb.differentiable (by norm_num)) hLip hL hM hf

end QG.Scalar.Fields
