import QG.Approximation.GramKernels.SplitReflection

/-! Momentum reversal conjugates the Hermite coefficients. Scalar reflection multiplies by the prescribed occupation character. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Boson


variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {A : Snapshot H} {G : FormPair}
    {x y u v : H.E} {a b z : Label}

variable (hh : 0 < h) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))

theorem reverse_wave (z : Label) (i : Fin (g+s)) :
    waveSlot B (reverseLabel z) i = conj (waveSlot B z i) := by
  simp [waveSlot,reverseLabel,project_neg]

theorem reverse_diag (z : Label) :
    siteForm h B (reverseLabel z) (reverseLabel z) = conj (siteForm h B z z) := by
  rw [siteForm,qForm_diag,qForm_diag]
  simp [reverseLabel]

theorem reverse_ket (z : Label) (m : Occupation (g+s)) :
    projectionCoeff hh B U (reverseLabel z) m = conj (projectionCoeff hh B U z m) := by
  induction m using occupation_induction with
  | zero => rw [projection_zero,reverse_diag,projection_zero,Complex.exp_conj]
  | succ m i ih =>
    apply mul_left_cancel₀ (normalization_ne hh m i)
    rw [projection_step,ih,reverse_wave,← map_mul,← projection_step,map_mul,normalization_conj]

theorem scalar_ket (hB : SplitReflection B) (z : Label) (m : Occupation (g+s)) :
    projectionCoeff hh B U (scalarLabel z) m =
      occSign (scalarSigns g s) m * projectionCoeff hh B U z m := by
  induction m using occupation_induction with
  | zero => rw [projection_zero,hB.diag,projection_zero]; simp [occSign]
  | succ m i ih =>
    apply mul_left_cancel₀ (normalization_ne hh m i)
    rw [projection_step,ih,hB.wave,occSign_add,occSign_step,
      mul_left_comm (normalization h m i),projection_step]
    ring

end QG.Approximation
