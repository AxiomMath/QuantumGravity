import QG.Scalar.Fields.Probes.Moments.ResponseSlopeAssignedWait
import QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut

/-! Exact half-energy prices on the marked letters and the diagonal
    clipped-moment step of both signed waits. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel QG.Boson Recognition QG.Spectral
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {x : Realized c}

private theorem response_half_price_from_first (S : Sectors x.H) (U : Unitary x.H x.H)
    {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ u y : x.H.E, Graph ((S.fock c.hbar).energy.power 1) (x.J.symm u) y →
      (S.fock c.hbar).energy.graphBound 1 (x.J.symm (U u)) (C * ‖y‖)) :
    ∀ u y : x.H.E, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) y →
      (S.fock c.hbar).energy.graphBound (1 / 2) (x.J.symm (U u)) (C * ‖y‖) := by
  let E := (S.fock c.hbar).energy
  let V := (x.J.trans U).trans x.J.symm
  let T := V.toLinearIsometry.toContinuousLinearMap
  have hE := (S.energyScale c.quantum).nonnegative
  have hApply (u : x.H.E) : T u = x.J.symm (U (x.J u)) := rfl
  have hT : ‖T‖ ≤ C := V.toLinearIsometry.norm_toContinuousLinearMap_le.trans hC
  have hEnd (u y : x.H.E) (hy : Graph (E.power 1) u y) : E.graphBound 1 (T u) (C * ‖y‖) := by
    rw [hApply]
    apply h
    rwa [x.J.symm_apply_apply]
  have hp := powerGraphBoundInterpolate E E hE hE zero_le_one zero_le_one T
    (zero_le_one.trans hC) hT hEnd (1 / 2) (by constructor <;> norm_num)
  rw [one_mul] at hp
  intro u y hy
  simpa only [hApply, x.J.apply_symm_apply] using hp (x.J.symm u) y hy

/-- The actual fixed probe preserves the half-energy graph used in the
    linear part of the insertion on a reached raised column. -/
theorem response_literal_probe_half_price (w : Field x) (a : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (z : Label) {L : ℝ} (hL : 0 < L) :
    ∃ C ≥ (1 : ℝ), ∀ u y : x.H.E, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) y →
      (S.fock c.hbar).energy.graphBound (1 / 2)
        (x.J.symm (w.W (responseProbe L (amplitude c.hbar z)) u)) (C * ‖y‖) := by
  obtain ⟨C, hC, h⟩ := response_literal_probe_cut_price w a S B hx z hL (m := 1) Nat.one_pos
  exact ⟨C, hC, response_half_price_from_first S _ hC (by simpa only [Nat.cast_one] using h)⟩

/-- The complete installed signed wait preserves the half-energy graph
    when its order-46/15 transfer is supplied. -/
theorem response_assigned_cutWait_half_price (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {p : Packets x} {A : CollisionData} {f : Factors x}
    (h : Assigned x f) (D : QG.Canonical.RadialProduct.Data p A f)
    (H : ResponseAssignedWaitTransfers D) (t : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ u y : x.H.E, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) y →
      (S.fock c.hbar).energy.graphBound (1 / 2) (x.J.symm (x.wait t u)) (C * ‖y‖) := by
  obtain ⟨C, hC, hWait⟩ := response_cutWait_orderOne_of_transfer S hF t
    (response_assigned_wait_transfer h D H t)
  exact ⟨C, hC, response_half_price_from_first S (x.wait t) hC hWait⟩

/-- Free spectral flight inside the installed wait commutes with the
    clipped moment graph on the same sector measure, for both signs,
    and retains its exact Hilbert norm. -/
theorem response_free_moment_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (t : ℝ) {d : ℕ} {u y : x.H.E} (hy : ResponseMomentGraph S d u y) :
    ResponseMomentGraph S d (x.F.free t u) (x.F.free t y) ∧ ‖x.F.free t y‖ = ‖y‖ := by
  refine ⟨?_, (lowerClock_freeUnitary x t).norm_map y⟩
  have hWave (v : x.H.E) (n : ℕ) : ∀ᵐ k ∂volume, S.wave n (x.F.free t v) k =
      forward c.hbar t (freeTotal c.hbar k).1 • S.wave n v k := by
    rw [hF, Fock.free]
    exact ((S.energy_graph (forwardBB c.hbar t).1 _ _).mp
      (graphBounded (S.fock c.hbar).energy (forwardBB c.hbar t) v)) n
  intro n
  filter_upwards [hWave u n, hWave y n, hy n] with k hu hy' hk
  rw [hu, hy', hk, smul_comm (forward c.hbar t (freeTotal c.hbar k).1) _ _]

end QG.Scalar.Fields
