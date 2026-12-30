import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadFormGrowth
import Mathlib.Analysis.CStarAlgebra.Basic

/-! A fixed spectral band controls the evolving part of a projected curve. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

private theorem projected_curve_derivative {H : Hilbert} (P : Op H) {v w : ℝ → H.E}
    (h : ∀ s, P (w s) = w s ∧ HasDerivAt v (w s) s) (s : ℝ) :
    HasDerivAt (fun q => P (v q)) (w s) s := by
  have hd : HasDerivAt (fun q => P (v q)) (P (w s)) s :=
    (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (h s).2
  rwa [(h s).1] at hd

private theorem projected_curve_remainder {H : Hilbert} (P : Op H) {v w : ℝ → H.E}
    (h : ∀ s, P (w s) = w s ∧ HasDerivAt v (w s) s) (r t : ℝ) :
    v r - P (v r) = v t - P (v t) := by
  have hd (s : ℝ) : HasDerivAt (fun q => v q - P (v q)) 0 s := by
    have hdiff : HasDerivAt (fun q => v q - P (v q)) (w s - w s) s :=
      (h s).2.sub (projected_curve_derivative P h s)
    rwa [sub_self] at hdiff
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) r t

/-- The form estimate controls the changing component. The component outside
the projection is fixed and is priced from the initial energy graph. -/
theorem broad_projection_growth {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {r t M B : ℝ} (hB : 0 ≤ B) (p : ℕ) (P : Op H) (hP : IsStarProjection P)
    (hCap : ∀ v, E.P (Iic B) (P v) = P v)
    (hComm : ∀ {v y}, Graph (E.power p) v y → Graph (E.power p) (P v) (P y))
    {v w : ℝ → H.E} (h : ∀ s, P (w s) = w s ∧ HasDerivAt v (w s) s)
    (hForm : ∀ s ∈ uIcc r t, ∀ y z, Graph (E.power p) (P (v s)) y →
      Graph (E.power ((p : ℝ) + p)) (P (v s)) z → |(⟪z, w s⟫_ℂ).re| ≤ M * ‖y‖ ^ 2)
    {y : H.E} (hy : Graph (E.power p) (v r) y) :
    E.graphBound p (v t) ((Real.exp (M * |t-r|) + 2) * ‖y‖) := by
  have hBand (s : ℝ) : E.P (Iic B) (P (v s)) = P (v s) ∧
      E.P (Iic B) (w s) = w s ∧ HasDerivAt (fun q => P (v q)) (w s) s := by
    refine ⟨hCap _, ?_, projected_curve_derivative P h s⟩
    simpa only [(h s).1] using hCap (w s)
  obtain ⟨z, hz, hzN⟩ := broad_capped_growth hE hB p hBand hForm (hComm hy)
  have hRem := graphSub hy (hComm hy)
  rw [projected_curve_remainder P h r t] at hRem
  have hGraph : Graph (E.power p) (v t) ((y - P y) + z) := by
    have ha := graphMem.mpr ((E.power p).graph.add_mem (graphMem.mp hRem) (graphMem.mp hz))
    simpa only [sub_add_cancel] using ha
  refine ⟨(y - P y) + z, hGraph, ?_⟩
  have hyP : ‖P y‖ ≤ ‖y‖ := by
    simpa only [one_mul] using P.le_of_opNorm_le hP.norm_le y
  calc
    _ ≤ ‖y - P y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ (‖y‖ + ‖P y‖) + Real.exp (M * |t-r|) * ‖P y‖ :=
      add_le_add (norm_sub_le _ _) hzN
    _ ≤ (‖y‖ + ‖y‖) + Real.exp (M * |t-r|) * ‖y‖ :=
      add_le_add (add_le_add le_rfl hyP) (mul_le_mul_of_nonneg_left hyP (Real.exp_pos _).le)
    _ = _ := by ring

/-- A curve with projected velocity stays fixed by the projection when its
initial vector is fixed. -/
theorem broad_projection_fixed {H : Hilbert} (P : Op H) {v w : ℝ → H.E}
    (h : ∀ s, P (w s) = w s ∧ HasDerivAt v (w s) s) {r : ℝ}
    (hr : P (v r) = v r) (s : ℝ) : P (v s) = v s := by
  have he := projected_curve_remainder P h r s
  rw [hr, sub_self] at he
  exact (sub_eq_zero.mp he.symm).symm

end QG.Scalar.Dynamics.Radiation
