import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationGraph

/-! Physical translation preserves the complete graph's norm. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

local instance translationIsometryLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 1200000

private theorem harmonicLp_norm_eq_of_modewise {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : HarmonicLp p} (h : ∀ l, ‖f l‖ = ‖g l‖) : ‖f‖ = ‖g‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [h]

private theorem lp_norm_eq_of_phase {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp ℂ p (volume : Measure Space3)} {phase : Space3 → ℂ}
    (hphase : ∀ k, ‖phase k‖ = 1) (h : ∀ᵐ k ∂volume, f k = phase k * g k) : ‖f‖ = ‖g‖ := by
  apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg f) (norm_nonneg g)).mp
  rw [ofReal_norm, ofReal_norm, Lp.enorm_def, Lp.enorm_def]
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [h] with k hk
  rw [hk, norm_mul, hphase, one_mul]

/-- Multiplication by the physical translation phase preserves each graph
component's weighted harmonic norm. -/
theorem norm_physicalTranslateModeGraph {Q : ℝ} (s : ℕ) (x : Space3) (z : ModeGraph Q) :
    ‖physicalTranslateModeGraph s x z‖ = ‖z‖ := by
  let z' := physicalTranslateModeGraph s x z
  let phase (l : ℤ) (k : Space3) := cis ((l : ℝ) * (Q * x 2) + ⟪k,x⟫_ℝ)
  have hphase (l : ℤ) (k : Space3) : ‖phase l k‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hv (l : ℤ) : ∀ᵐ k ∂volume, z'.val.1 l k = phase l k * z.val.1 l k := by
    filter_upwards [graphDensity_physicalTranslateModeGraph s x z l] with k hk
    rw [← congrFun (weightedMode_graphDensity s z' l) k, ← congrFun (weightedMode_graphDensity s z l) k]
    change (auxModeWeight s l k : ℂ) * graphDensity s z' l k =
      phase l k * ((auxModeWeight s l k : ℂ) * graphDensity s z l k)
    rw [hk]
    unfold physicalTranslateModes phase
    ring
  have hd₁ (i : Axis) (l : ℤ) :
      ∀ᵐ k ∂volume, z'.val.2.1 i l k = phase l k * z.val.2.1 i l k := by
    filter_upwards [z'.property.1 i l, z.property.1 i l, hv l] with k h₁ h₂ hk
    rw [h₁, h₂, hk]
    ring
  have hd₂ (i : Axis) (l : ℤ) :
      ∀ᵐ k ∂volume, z'.val.2.2 i l k = phase l k * z.val.2.2 i l k := by
    filter_upwards [z'.property.2 i l, z.property.2 i l, hv l] with k h₁ h₂ hk
    rw [h₁, h₂, hk]
    ring
  have h₀ : ‖z'.val.1‖ = ‖z.val.1‖ :=
    harmonicLp_norm_eq_of_modewise fun l => lp_norm_eq_of_phase (hphase l) (hv l)
  have h₁ (i : Axis) : ‖z'.val.2.1 i‖₊ = ‖z.val.2.1 i‖₊ :=
    NNReal.eq (harmonicLp_norm_eq_of_modewise fun l => lp_norm_eq_of_phase (hphase l) (hd₁ i l))
  have h₂ (i : Axis) : ‖z'.val.2.2 i‖₊ = ‖z.val.2.2 i‖₊ :=
    NNReal.eq (harmonicLp_norm_eq_of_modewise fun l => lp_norm_eq_of_phase (hphase l) (hd₂ i l))
  change ‖z'.val‖ = ‖z.val‖
  simp only [Prod.norm_def, @Pi.norm_def _ _ _ _, h₀, h₁, h₂]

theorem norm_physicalTranslateAuxiliaryModeGraph {Q : ℝ} (s : ℕ) (x : Space3)
    (z : AuxiliaryModeGraph Q) : ‖fun j => physicalTranslateModeGraph s x (z j)‖ = ‖z‖ := by
  have h (j : AuxiliarySlot) : ‖physicalTranslateModeGraph s x (z j)‖₊ = ‖z j‖₊ :=
    NNReal.eq (norm_physicalTranslateModeGraph s x (z j))
  simp only [Pi.norm_def, h]

@[simp] theorem physicalTranslateModeGraph_zero {Q : ℝ} (s : ℕ) (x : Space3) :
    physicalTranslateModeGraph (Q := Q) s x 0 = 0 :=
  norm_eq_zero.mp ((norm_physicalTranslateModeGraph s x 0).trans (norm_zero))

end QG.Scalar.Geometry.AuxiliaryPrice
