import QG.Scalar.Geometry.Normalization.VacuumQuarticJets
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A nondegenerate quartic direction makes every nearby fiber meet
the zero set in at most one point. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

/-- Positive fourth derivative on an affine interval prohibits two
zeros of a nonnegative scalar vacuum field on that interval. -/
theorem vacuum_affineLine_zero_eq {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z v : Space3} {a b s t : ℝ}
    (h4 : ∀ r ∈ Ioo a b, 0 < iteratedFDeriv ℝ 4 h (z + r • v) (fun _ => v))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs0 : h (z + s • v) = 0) (ht0 : h (z + t • v) = 0) : s = t := by
  let f : ℝ → ℝ := fun r => h (z + r • v)
  have hf : ContDiff ℝ 4 f := hh.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hmono : StrictMonoOn (iteratedDeriv 3 f) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hf.continuous_iteratedDeriv 3 (by decide)).continuousOn
    intro r hr
    rw [interior_Icc] at hr
    rw [← iteratedDeriv_succ]
    exact (iteratedDeriv_affineLine hh (k := 4) (by decide) z v r).symm ▸ h4 r hr
  refine hmono.injOn hs ht ?_
  have hjet (r : ℝ) (hr : h (z + r • v) = 0) : iteratedDeriv 3 f r = 0 :=
    (iteratedDeriv_affineLine hh (k := 3) (by decide) z v r).trans
      (vacuum_cubic_directional_jet_zero hh hn he hr v)
  exact (hjet s hs0).trans (hjet t ht0).symm

end QG.Scalar.Geometry
