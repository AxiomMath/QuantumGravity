import QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

/-! Closing the fixed slope when the signed cut waits have the installed
    transfer graphs. The incident cut pullback is a separate comparison. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The existing exact wait transfer yields the order-one cut estimate
    by interpolation on the maximal cut-energy domain. -/
theorem response_cutWait_orderOne_of_transfer (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (t : ℝ)
    (h : ResponseWaitTransfer x ((x.J.trans (x.wait t)).trans x.J.symm)) :
    ∃ C ≥ (1 : ℝ), ∀ u y : x.H.E,
      Graph ((S.fock c.hbar).energy.power 1) (x.J.symm u) y →
      (S.fock c.hbar).energy.graphBound 1 (x.J.symm (x.wait t u)) (C * ‖y‖) := by
  let U := (x.J.trans (x.wait t)).trans x.J.symm
  let P := U.toLinearIsometry.toContinuousLinearMap
  let C := max 1 h.gain
  have hC : 1 ≤ C := le_max_left _ _
  have hE : x.F.energy.nonnegative := (freeOrbit x.F c.quantum).positive
  have hP : ‖P‖ ≤ C := U.toLinearIsometry.norm_toContinuousLinearMap_le.trans hC
  have hBound := powerGraphBoundInterpolate x.F.energy x.F.energy hE hE
    (by norm_num : 0 ≤ (46 / 15 : ℝ)) (by norm_num : 0 ≤ (46 / 15 : ℝ))
    P (zero_le_one.trans hC) hP (fun u y hy => by
      obtain ⟨z, hz, hzn⟩ := h.graph hy
      exact ⟨z, hz, hzn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩)
    (15 / 46) (by constructor <;> norm_num)
  rw [show (46 / 15 : ℝ) * (15 / 46) = 1 by norm_num] at hBound
  refine ⟨C, hC, fun u y hy => ?_⟩
  have hy' : Graph (x.F.energy.power 1) (x.J.symm u) y := by rwa [hF]
  have hApply : P (x.J.symm u) = x.J.symm (x.wait t u) := by
    change U (x.J.symm u) = _
    simp only [U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  simpa only [hF, hApply] using hBound (x.J.symm u) y hy'

/-- Use the actual installed cut-wait transfers and the incoming cut
    comparison to obtain the original same-scale slope. -/
theorem responseSlope_of_assigned_cutWaitTransfers (w : Field x) (s : TestsAtMarks)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B)
    {p : Packets x} {A : CollisionData} {f : Factors x}
    (hAssigned : Assigned x f) (data : QG.Canonical.RadialProduct.Data p A f)
    (hTransfers : ResponseAssignedWaitTransfers data)
    {L K : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hInitial : ∀ u y : x.H.E, Graph (x.F.energy.power (23 / 15)) u y →
      (S.fock c.hbar).energy.graphBound 1 (x.J.symm u) (K * ‖y‖)) :
    SlopeAt w s L (fun v => deriv (fun b => quantumResponse w s L b v) 0) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hPos : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨C, hC, hLab⟩ := response_laboratoryStone_of_cutWaits w s a S B hx hPos hK
    hInitial (fun t _ => response_cutWait_orderOne_of_transfer S hF t
      (response_assigned_wait_transfer hAssigned data hTransfers t))
  exact (responseSlope_of_finiteBandInsertions w s hPos hC
    (response_finiteBandStone_of_lab w s S hF hL hC hLab)).1

end QG.Scalar.Fields
