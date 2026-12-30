import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Selection of a common approximate opening value before the incident family. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- At each real scale choose one admissible value within inverse scale
of the infimum feasible tolerance. The approximation tests may depend on
that tolerance, with no monotonicity in it. -/
theorem newton_band_value {e : ℝ} {Q : ℝ → ℝ → ℝ → Prop}
    (h : ∀ η > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∃ d, |d - e| ≤ η ∧ Q L η d) :
    ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 e) ∧
      ∀ r > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∃ η ≤ r, Q L η (d L) := by
  classical
  let errors (L : ℝ) := {η | 0 < η ∧ ∃ d, |d - e| ≤ η ∧ Q L η d}
  have lower (L : ℝ) : BddBelow (errors L) := ⟨0, fun _ hη => hη.1.le⟩
  have choices : ∀ᶠ L : ℝ in atTop, ∃ d η,
      η < sInf (errors L) + L⁻¹ ∧ |d - e| ≤ η ∧ Q L η d := by
    filter_upwards [h 1 one_pos, eventually_gt_atTop (0:ℝ)] with L h₁ hL
    have he : (errors L).Nonempty := ⟨1,one_pos,h₁⟩
    obtain ⟨η,⟨_,d,hd,hQ⟩,hη⟩ :=
      exists_lt_of_csInf_lt he (lt_add_of_pos_right _ (inv_pos.mpr hL))
    exact ⟨d,η,hη,hd,hQ⟩
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp choices
  let d (L : ℝ) := if hL : L₀ ≤ L then (h₀ L hL).choose else e
  have test (r : ℝ) (hr : 0 < r) :
      ∀ᶠ L : ℝ in atTop, ∃ η < r, |d L - e| ≤ η ∧ Q L η (d L) := by
    have hi : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    filter_upwards [eventually_ge_atTop L₀,h _ (half_pos hr),hi.eventually_le_const (half_pos hr)]
      with L hL hTest hInv
    obtain ⟨η,hη,hde,hQ⟩ := (h₀ L hL).choose_spec
    have hinf := csInf_le (lower L) (show r/2 ∈ errors L from ⟨half_pos hr,hTest⟩)
    rw [show d L = (h₀ L hL).choose from dite_eq_left hL]
    exact ⟨η,by linarith only [hη,hinf,hInv],hde,hQ⟩
  refine ⟨d, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro r hr
    filter_upwards [test r hr] with L hL
    obtain ⟨η,hη,hd,_⟩ := hL
    rw [Real.dist_eq]
    exact hd.trans_lt hη
  · intro r hr
    filter_upwards [test r hr] with L hL
    obtain ⟨η,hη,_,hQ⟩ := hL
    exact ⟨η,hη.le,hQ⟩

end QG.Scalar.Laboratory
