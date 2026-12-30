import QG.Scalar.Geometry.Flow.CutFlow

/-! Passage of a uniform weighted norm bound to a phase-coordinate limit. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048

/-- The weighted Fourier norm is continuous in its completed phase
coordinates at every order. -/
theorem xNorm_limit_le {m : ℕ} {u : ℕ → Amp} {y : Amp}
    (hu : ∀ N, X m (u N)) (hy : X m y)
    (h : Tendsto (fun N => coordinates m (u N)) atTop (𝓝 (coordinates m y)))
    {L : ℝ} (hL : ∀ N, xNorm m (u N) ≤ L) : xNorm m y ≤ L := by
  have he {v : Amp} (hv : X m v) : phaseXTwo (coordinates m v) = xNorm m v := by
    unfold phaseXTwo
    rw [← xNorm_sq hv, Real.sqrt_sq (xNorm_nonneg _ _)]
  have ht := (phaseXTwo_continuous.tendsto (coordinates m y)).comp h
  rw [he hy] at ht
  exact le_of_tendsto' ht (fun N => by simpa only [Function.comp_apply, he (hu N)] using hL N)

end QG.Scalar.Geometry.Dirichlet
