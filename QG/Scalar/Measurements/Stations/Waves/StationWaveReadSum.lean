import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! A real readout of a sum over modes and integer time frequencies. -/

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Summing the direct and reflected frequency reads in each mode doubles the
imaginary part of the same test against the unconditional sum. -/
theorem stationWaveReadSum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {y : ι × ℤ → E} {z : E} (h : HasSum y z) (u : E) (a : ι → ℝ)
    (hRow : ∀ i : ι, HasSum (fun n : ℤ =>
      (⟪u,y (i,n)⟫_ℂ).im + (⟪u,y (i,-n)⟫_ℂ).im) (a i)) :
    HasSum a (2 * (⟪u,z⟫_ℂ).im) := by
  let read (p : ι × ℤ) := (⟪u,y p⟫_ℂ).im
  have hread : HasSum read (⟪u,z⟫_ℂ).im :=
    Complex.hasSum_im ((innerSL ℂ u).hasSum h)
  have hsingle (i : ι) : HasSum (fun n : ℤ => read (i,n)) (∑' n : ℤ, read (i,n)) :=
    (hread.summable.prod_factor i).hasSum
  have htotal := (hread.prod_fiberwise hsingle).mul_left 2
  refine htotal.congr_fun (fun i => ?_)
  have hreflect : HasSum (fun n : ℤ => read (i,-n)) (∑' n : ℤ, read (i,n)) :=
    (Equiv.neg ℤ).hasSum_iff.mpr (hsingle i)
  simpa only [two_mul] using (hRow i).unique ((hsingle i).add hreflect)

end QG.Scalar.Measurements.Stations
