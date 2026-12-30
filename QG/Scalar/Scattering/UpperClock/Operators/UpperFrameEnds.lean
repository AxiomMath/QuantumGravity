import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds

/-! The prescribed upper frame exchange has trivial free ends. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Canonical.UpperClock
open ScalarModel RadialDelay RadialGroup QG.Scalar.Scattering

open private translates_of_strong_and_graphBounds from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds
open private free_cancel from QG.Scalar.Scattering.Radial.RadialTranslateComposition

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ}

/-- The frame exchange and its inverse preserve each positive energy power
graph with uniform constants at both free ends. -/
theorem Data.swap_uniformTranslateGraphBounds (R : Data d V) (out : Bool) :
    UniformTranslateGraphBound x R.frame.swap out ∧
      UniformTranslateGraphBound x R.frame.swap.symm out :=
  uniformTranslateGraphBounds_of_cells _ (fun j => (R.frame.cells j).2.2.2)
    (fun v => (R.below v).2.1) out

/-- The upper frame exchange is asymptotically the identity at both ends,
in Hilbert norm and on each fixed positive energy graph. -/
theorem Data.swap_trivialEnds (R : Data d V) : trivialEnds x R.frame.swap := by
  intro out
  obtain ⟨hU,hUs⟩ := R.swap_uniformTranslateGraphBounds out
  have hstrong (v : x.H.E) :
      Tendsto (fun t => freeTranslate x R.frame.swap t v) (times out)
        (𝓝 ((1 : Op x.H) v)) := by
    have hnorm (t : ℝ) :
        ‖freeTranslate x R.frame.swap t v - v‖ =
          ‖R.frame.swap (x.F.free t v) - x.F.free t v‖ := by
      have hc : x.F.free (-t) (x.F.free t v) = v := by
        simpa only [neg_neg] using free_cancel x (-t) v
      rw [freeTranslate_apply, ← free_norm (-t) (R.frame.swap (x.F.free t v) - x.F.free t v),
        map_sub, hc]
    have ht : Tendsto (fun t => R.frame.swap (x.F.free t v) - x.F.free t v)
        (times out) (𝓝 0) := R.frame.swap_freeDifference out v
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [one_apply_eq_self, dist_eq_norm, hnorm, norm_zero] using ht.norm
  have ht := translates_of_strong_and_graphBounds R.frame.swap out 1 hstrong hU
  refine ⟨ht, translates_symm ht (fun v => by simp only [one_apply_eq_self])
    hUs (fun _ _ v => by simpa only [one_apply_eq_self] using v.property)⟩

end QG.Canonical.UpperClock
