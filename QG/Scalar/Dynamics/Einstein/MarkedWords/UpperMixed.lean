import QG.Scalar.Fields.Probes.Moments.ResponsePostProbePartition
import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord

/-! Mixed graph transport from the upper return to the full signed wait. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Scattering
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

theorem ResponseCutMixedBound.norm_le {S : Sectors x.H} {v : x.H.E} {M : ℝ}
    (hv : ResponseCutMixedBound x S v M) : ‖v‖ ≤ M := by
  obtain ⟨z, y, hz, _, hN⟩ := hv
  have hNorm := powerExpansive (S.energyScale c.quantum).nonnegative (by norm_num) hz
  rw [x.J.symm.norm_map] at hNorm
  exact hNorm.trans ((le_add_of_nonneg_right (norm_nonneg y)).trans hN)

/-- Restoring the two lower radial factors costs the entering Hilbert norm
in the mixed cut graph, uniformly over the signed date. -/
theorem response_upper_wait_mixed (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p : Packets x} {collision : CollisionData} {f : Factors x} (h : Assigned x f)
    (R : QG.Canonical.RadialProduct.Data p collision f) {out : Bool} (hEnd : R.EndGraphBounds out) :
    ∃ C ≥ (0 : ℝ), ∀ (t : ℝ) (v : x.H.E) {P : ℝ},
      ResponseCutMixedBound x S (x.J (response_wait_without_lower R t (x.J.symm v))) P →
      ResponseCutMixedBound x S (x.wait t v) (P + C * ‖v‖) := by
  have hComparison : ∃ J > (0 : ℝ), ∀ (t : ℝ) (v : x.H.E), x.F.energy.graphBound 1
      (x.J.symm (x.wait t (x.J v)) - response_wait_without_lower R t v) (J * ‖v‖) := by
    have hFree (t : ℝ) (u : x.H.E) : lowerClock_freeUnitary x t u = x.F.free t u := rfl
    simpa only [response_wait_without_lower, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_trans, hFree] using
        response_assigned_wait_lower_difference_of_end_graphs h R hEnd (a := 1) zero_le_one
  obtain ⟨J, hJ, hLower⟩ := hComparison
  let K := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K * J, mul_nonneg hK hJ.le, ?_⟩
  intro t v P hv
  obtain ⟨e, he, hE⟩ := hLower t (x.J.symm v)
  rw [x.J.apply_symm_apply, hF] at he
  rw [x.J.symm.norm_map] at hE
  obtain ⟨z, y, hz, hy, hN⟩ := hv
  rw [x.J.symm_apply_apply] at hz hy
  obtain ⟨z', y', hz', hy', hN'⟩ := response_raised_moment_add_error S c.quantum hz hy he
  refine ⟨z', y', hz', hy', hN'.trans (add_le_add hN ?_)⟩
  exact (mul_le_mul_of_nonneg_left hE hK).trans_eq (mul_assoc K J ‖v‖).symm

end QG.Scalar.Fields
