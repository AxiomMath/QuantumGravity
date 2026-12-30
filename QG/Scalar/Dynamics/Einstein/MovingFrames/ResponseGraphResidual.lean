import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseGraphDerivative
import QG.Spectral.Displacement
import Mathlib.Analysis.Calculus.MeanValue

/-! A signed residual estimate on a fixed spectral graph. -/

noncomputable section

open Set
open scoped Interval

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields QG.Spectral

set_option autoImplicit false

/-- A uniform graph bound on the transported residual controls the endpoint
column over the interval, in either time direction. -/
theorem response_graph_residual {H : Hilbert} {J E : Spectrum H}
    {U : ℝ → ℝ → Unitary H H} {T : ℝ → Module.End ℂ (movingEnergyCore J)}
    (hE : E.nonnegative) (hId : ∀ r v, U r r v = v)
    (hComp : ∀ r s t v, U s t (U r s v) = U r t v)
    (hD : ∀ r t (v : movingEnergyCore J), ∃ w : movingEnergyCore J,
      U r t v.1 = w.1 ∧ HasDerivAt (fun s => U r s v.1) (T t w).1 t)
    {r t M : ℝ} {m : ℕ} {x : ℝ → movingEnergyCore J} (hx : x r = 0)
    (h : ∀ s ∈ uIcc r t, ∃ f : movingEnergyCore J,
      HasDerivAt (fun a => (x a).1) ((T s (x s)).1 + f.1) s ∧
        E.graphBound m (U s t f.1) M) :
    E.graphBound m (x t).1 (|t - r| * M) := by
  apply graphBound_of_displacementPowerCuts E hE (Nat.cast_nonneg m)
  intro n _
  let K := displacementPowerCut E m n
  let F (s : ℝ) := K (U s t (x s).1)
  have hStep (s : ℝ) (hs : s ∈ uIcc r t) : ∃ z, HasDerivAt F z s ∧ ‖z‖ ≤ M := by
    obtain ⟨f, hf, z, hz, hzNorm⟩ := h s hs
    have hd := response_graph_derivative hId hComp hD hf (t := t)
    refine ⟨K (U s t f.1), (K.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd, ?_⟩
    exact (displacementPowerCut_norm_le E hE (Nat.cast_nonneg m) n hz).trans hzNorm
  have hBound := (convex_uIcc r t).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hStep s hs).choose_spec.1.differentiableAt)
    (fun s hs => by
      obtain ⟨z, hd, hnorm⟩ := hStep s hs
      rwa [hd.deriv]) left_mem_uIcc right_mem_uIcc
  have hStart : F r = 0 := by simp only [F, hx, Submodule.coe_zero, map_zero]
  have hEnd : F t = K (x t).1 := by simp only [F, hId]
  simpa only [hEnd, hStart, sub_zero, Real.norm_eq_abs, mul_comm M |t - r|] using hBound

end QG.Scalar.Dynamics.Einstein
