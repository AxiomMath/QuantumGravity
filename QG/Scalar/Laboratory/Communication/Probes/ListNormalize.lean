import QG.Scalar.Laboratory.Communication.Controllers.MomentumPrice

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

variable {H : Hilbert}

def JointEstimate (c : Constants) (S : Sectors H) (K : Modes d × Modes e → ℂ) (A : ℝ) : Prop :=
  ∃ V : Op H, ‖V‖ ≤ A ∧
    ∀ v w, ⟪v,V w⟫_ℂ = normal S K v (graphInverse (S.jointEnergy c.hbar 1) 3 w)

theorem scaled_joint {c : Constants} {S : Sectors H} {B : ℝ}
    {G : Modes d × Modes e → ℝ}
    (h : ∀ K : Modes d × Modes e → ℂ, Measurable K →
      (∀ p, ‖K p‖ ≤ G p) → JointEstimate c S K B)
    {C : ℝ} (hC : 0 < C) {K : Modes d × Modes e → ℂ} (hK : Measurable K)
    (hDom : ∀ p, ‖K p‖ ≤ C * G p) :
    JointEstimate c S K (C * B) := by
  let L (p : Modes d × Modes e) := (C : ℂ)⁻¹ * K p
  have hL : Measurable L := measurable_const.mul hK
  have hLdom (p : Modes d × Modes e) : ‖L p‖ ≤ G p := by
    dsimp only [L]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC.le, inv_mul_le_iff₀ hC]
    exact hDom p
  obtain ⟨V, hV, hForm⟩ := h L hL hLdom
  refine ⟨(C : ℂ) • V, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC.le]
    exact mul_le_mul_of_nonneg_left hV hC.le
  intro v w
  rw [smul_apply, inner_smul_right, hForm]
  unfold normal
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [Removal.entry, L, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hC.ne'), one_mul]

end QG.Scalar.Measurements.Laboratory
