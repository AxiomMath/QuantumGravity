import QG.Approximation.GramKernels.EscapingAxis

/-! Interaction with scalar coherent shifts on moving tests. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel

variable {α : Type} {l : Filter α} {U : Ultrafilter α} {K : Set Label}
    {h : ℝ} {f : α → Test} {n : α → ℕ} {z : α → Label}

theorem fullForm_star (h : ℝ) (z w : Label) :
    conj (fullForm h z w) = fullForm h w z := by
  rw [fullForm,qForm_eq,qForm_eq]
  simp only [map_mul,map_add,map_neg,Complex.conj_ofReal,Complex.conj_I]
  rw [real_inner_comm (inL2.toLinearMap z.1) (inL2.toLinearMap w.1),
    real_inner_comm (inL2.toLinearMap z.2) (inL2.toLinearMap w.2),
    real_inner_comm (inL2.toLinearMap z.1) (inL2.toLinearMap w.2),
    real_inner_comm (inL2.toLinearMap z.2) (inL2.toLinearMap w.1)]
  push_cast
  ring

theorem flag_left (h : ℝ) (p : FlagPoint) (f : Test) (z : Label) :
    fullForm h (flag f p) z =
      -(temp h : ℂ) * (↑(p.1 * flat (scalarSlot f) z.1 + p.2 * flat (scalarSlot f) z.2) +
        Complex.I * ↑(p.1 * flat (scalarSlot f) z.2 - p.2 * flat (scalarSlot f) z.1)) := by
  simp only [fullForm_eq,flag,sigma,flat_eq_inner,map_smul,real_inner_smul_left]

theorem Escapes.left (hz : Escapes l f z) (h : ℝ) (p : FlagPoint) :
    Tendsto (fun i => fullForm h (flag (f i) p) (z i)) l (𝓝 0) := by
  have hr := (hz.1.const_mul p.1).add (hz.2.const_mul p.2)
  have hi := (hz.2.const_mul p.1).sub (hz.1.const_mul p.2)
  have hc := (hr.ofReal.add (hi.ofReal.const_mul Complex.I)).const_mul (-(temp h : ℂ))
  simpa [flag_left] using hc

theorem Escapes.right (hz : Escapes l f z) (h : ℝ) (p : FlagPoint) :
    Tendsto (fun i => fullForm h (z i) (flag (f i) p)) l (𝓝 0) := by
  have ht : Tendsto (fun i => conj (fullForm h (flag (f i) p) (z i))) l (𝓝 (conj 0)) :=
    (continuous_star.tendsto _).comp (hz.left h p)
  simpa only [fullForm_star,map_zero] using ht

end QG.Approximation
