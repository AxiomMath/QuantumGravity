import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiating a moving core column transported to a fixed date. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields

set_option autoImplicit false

/-- Transport to a fixed date cancels the generator in the column derivative. -/
theorem response_graph_derivative {H : Hilbert} {J : Spectrum H}
    {U : ℝ → ℝ → Unitary H H} {T : ℝ → Module.End ℂ (movingEnergyCore J)}
    (hId : ∀ r v, U r r v = v)
    (hComp : ∀ r s t v, U s t (U r s v) = U r t v)
    (hD : ∀ r t (v : movingEnergyCore J), ∃ w : movingEnergyCore J,
      U r t v.1 = w.1 ∧ HasDerivAt (fun a => U r a v.1) (T t w).1 t)
    {s t : ℝ} {x : ℝ → movingEnergyCore J} {f : movingEnergyCore J}
    (hx : HasDerivAt (fun a => (x a).1) ((T s (x s)).1 + f.1) s) :
    HasDerivAt (fun a => U a t (x a).1) (U s t f.1) s := by
  let e (a : ℝ) := (x a).1 - U s a (x s).1
  let F (a : ℝ) := U a t (x a).1
  have he : HasDerivAt e f.1 s := by
    obtain ⟨w, hw, hd⟩ := hD s s (x s)
    rw [show w = x s from Subtype.ext (hw.symm.trans (hId s _))] at hd
    simpa only [e, add_sub_cancel_left] using hx.fun_sub hd
  have he₀ : e s = 0 := by simp only [e, hId, sub_self]
  have hMove (a : ℝ) : U a t (e a) = F a - F s := by
    dsimp only [e, F]
    rw [map_sub, hComp]
  have hForward : Tendsto (fun a => U s a f.1) (𝓝 s) (𝓝 f.1) := by
    obtain ⟨_, _, hd⟩ := hD s s f
    simpa only [hId] using hd.continuousAt.tendsto
  have hBack : Tendsto (fun a => U a t f.1) (𝓝 s) (𝓝 (U s t f.1)) := by
    refine (tendsto_const_nhds (x := U s t f.1)).congr_dist ?_
    have hd : Tendsto (fun a => dist (U s a f.1) f.1) (𝓝 s) (𝓝 0) := by
      simpa only [dist_self] using hForward.dist (tendsto_const_nhds (x := f.1))
    exact hd.congr fun a => by rw [← (U a t).dist_map, hComp]
  have hSlope : Tendsto (fun a => (a-s)⁻¹ • e a) (𝓝[≠] s) (𝓝 f.1) := by
    exact he.tendsto_slope.congr fun a => by rw [slope_def_module, he₀, sub_zero]
  have hMoved : Tendsto (fun a => U a t ((a-s)⁻¹ • e a)) (𝓝[≠] s) (𝓝 (U s t f.1)) := by
    refine (hBack.mono_left nhdsWithin_le_nhds).congr_dist ?_
    simpa only [LinearIsometryEquiv.dist_map, dist_self] using
      (tendsto_const_nhds (x := f.1)).dist hSlope
  change HasDerivAt F (U s t f.1) s
  apply hasDerivAt_iff_tendsto_slope.mpr
  exact hMoved.congr fun a => by
    rw [slope_def_module, map_real_smul (U a t) (U a t).continuous, hMove]

end QG.Scalar.Dynamics.Einstein
