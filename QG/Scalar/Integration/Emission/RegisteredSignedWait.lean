import QG.Scalar.Integration.Propagation.RegisteredJointSum
import QG.Scalar.Integration.Emission.RegisteredReceiptInverse
import QG.Scalar.Fields.Probes.Moments.ResponseSignedPlacement
import QG.Scalar.Fields.Probes.Moments.ResponseLowBand
import QG.Scalar.Scattering.Gram
import QG.Boson.JointFlight

/-! The applied wait on both cuts, uniformly for all real times.
Return from the physical energy only once, and commute the joint
multiplier through the exact free flight in spectral coordinates. -/

noncomputable section

open Set MeasureTheory
namespace QG.Scalar.Integration

open ScalarModel Witness Boson Recognition QG.Spectral
open Fields (response_physical_wait_power_graph response_cut_wait_spectral)
open private Sectors.energy_bounded_wave Sectors.joint_power_wave from QG.Boson.JointFlight
open private receipt_of_orders from QG.Scalar.Integration.Emission.RegisteredReceiptInverse

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

/-- The two sharp power bounds on the installed identification.
Use the whole physical energy domain in the reverse direction. -/
structure RegisteredCutOrders (x : Realized c) : Prop where
  forward : ∀ q, 0 ≤ q → ∃ C ≥ (0:ℝ), ∀ v w, Graph (x.F.energy.power q) v w →
    x.D.energy.graphBound q (x.J v) (C * ‖w‖)
  inverse : ∀ q, 0 ≤ q → ∃ C ≥ (0:ℝ), ∀ v w, Graph (x.D.energy.power (lateInverseOrder q)) v w →
    x.F.energy.graphBound q (x.J.symm v) (C * ‖w‖)
  joint : JointOrders x.F (x.J.trans x.energyMap)

namespace RegisteredCutOrders

variable (h : RegisteredCutOrders x)

include h in
theorem receipt : ReceiptInverse x :=
  receipt_of_orders x (h.inverse 1 zero_le_one) (h.inverse 2 (by norm_num))
    (h.forward 2 (by norm_num))

include h in
theorem smooth (v : x.H.E) :
    (∀ q, 0 ≤ q → v ∈ (x.F.energy.power q).domain) ↔
      ∀ q, 0 ≤ q → x.J v ∈ (x.D.energy.power q).domain := by
  constructor
  · intro hv q hq
    obtain ⟨C, _, hf⟩ := h.forward q hq
    obtain ⟨w, hw⟩ := graphExists.mp (hv q hq)
    exact (hf v w hw).choose_spec.1.choose
  · intro hv q hq
    obtain ⟨C, _, hi⟩ := h.inverse q hq
    obtain ⟨w, hw⟩ := graphExists.mp (hv (lateInverseOrder q) (by unfold lateInverseOrder; positivity))
    have hu := (hi (x.J v) w hw).choose_spec.1.choose
    rwa [x.J.symm_apply_apply] at hu

include h in
theorem wait {q : ℝ} (hq : 0 ≤ q) :
    ∃ C ≥ (0:ℝ), ∀ t v w, Graph (x.F.energy.power (lateInverseOrder q)) v w →
      x.F.energy.graphBound q (x.J.symm (x.wait t (x.J v))) (C * ‖w‖) := by
  obtain ⟨M, hm, hi⟩ := h.inverse q hq
  obtain ⟨K, hk, hf⟩ := h.forward (lateInverseOrder q) (by unfold lateInverseOrder; positivity)
  refine ⟨M * K, mul_nonneg hm hk, fun t v w hw => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hf v w hw
  obtain ⟨hw', he⟩ := response_physical_wait_power_graph x t _ hy
  obtain ⟨z, hz, hzb⟩ := hi _ _ hw'
  rw [he] at hzb
  exact ⟨z, hz, hzb.trans ((mul_le_mul_of_nonneg_left hyb hm).trans_eq (mul_assoc _ _ _).symm)⟩

private theorem free_joint {H : Hilbert} (S : Sectors H) (h p t : ℝ)
    {v w : H.E} (hw : Graph ((S.jointEnergy h 1).power p) v w) :
    Graph ((S.jointEnergy h 1).power p) ((S.fock h).free t v) ((S.fock h).free t w) := by
  apply (Sectors.joint_power_wave S h 1 p _ _).mpr
  intro n
  unfold Fock.free
  filter_upwards [(Sectors.joint_power_wave S h 1 p v w).mp hw n,
    Sectors.energy_bounded_wave S (forwardBB h t) n v,
    Sectors.energy_bounded_wave S (forwardBB h t) n w]
    with k hg hv hw'
  rw [hw', hv, hg, smul_smul, smul_smul, mul_comm]

include h in
/-- On the actual maximal sum graph one order and one constant
work for every signed flight, with no dependence on the incident cutoff. -/
theorem jointWait (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {p : ℝ} (hp : 0 ≤ p) :
    let A := S.jointEnergy c.hbar 1
    ∃ q C : ℝ, 0 ≤ q ∧ 0 < C ∧ ∀ t v w, Graph (A.power q) v w →
      A.graphBound p (x.J.symm (x.wait t (x.J v))) (C * ‖w‖) := by
  intro A
  let U := x.J.trans x.energyMap
  have hu : JointOrders (S.fock c.hbar) U := hF ▸ h.joint
  obtain ⟨hf, hi⟩ := hu.sum c.quantum
  obtain ⟨s, M, hs, hm, hM⟩ := hi p hp
  obtain ⟨q, K, hq, hk, hK⟩ := hf s hs
  refine ⟨q, M*K, hq, mul_pos hm hk, fun t v w hw => ?_⟩
  obtain ⟨z, hz, hzb⟩ := hK ⟨v, hw.choose⟩
  rw [graphValue hw _] at hzb
  have ht : Graph (A.power s) (x.F.free t (U v)) (x.F.free t z) := by
    rw [hF]
    exact free_joint S c.hbar s t hz
  obtain ⟨y, hy, hyb⟩ := hM ⟨_, ht.choose⟩
  rw [graphValue ht _, Scattering.free_norm] at hyb
  rw [response_cut_wait_spectral]
  exact ⟨y, hy, hyb.trans ((mul_le_mul_of_nonneg_left hzb hm.le).trans_eq (mul_assoc _ _ _).symm)⟩

end RegisteredCutOrders
end QG.Scalar.Integration
