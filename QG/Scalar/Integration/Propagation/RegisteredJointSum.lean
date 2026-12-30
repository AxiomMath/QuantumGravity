import QG.Scalar.Integration.Propagation.RegisteredFamilyPowers
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals

/-! `sp:V:placement` and `sp:V:graphs`. Convert the canonical joint powers into bounds on
the single sector multiplier 1 + N + D. The incoming order and both constants precede any
application to a column. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.JointOrders

open ScalarModel Boson Recognition QG.Spectral
open Fields (rareReturn_incident_joint_of_marginal_graphs)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H : Hilbert} {S : Sectors H} {h : ℝ} {U : Unitary H H}

private theorem joined (hh : 0 < h) (hu : Canonical.DS.jointPowers (S.fock h) U) :
    GraphControl (S.jointEnergy h 1) U := by
  intro p hp
  obtain ⟨m, hm⟩ := exists_nat_ge p
  obtain ⟨q, C, hq, hC, price⟩ := hu m (Nat.cast_nonneg m)
  refine ⟨q, 2^m * (C * 2), hq, by positivity, fun v => ?_⟩
  let z := (S.jointEnergy h 1).power q v
  obtain ⟨⟨n, hn, hnb⟩, e, he, heb⟩ := marginals (S := S) hh hq
    (v := v.val) (z := z) ⟨v.property, rfl⟩
  obtain ⟨a, b, ha, hb, hab⟩ := price v n e hn he
  obtain ⟨y, hy, hyb⟩ := rareReturn_incident_joint_of_marginal_graphs S hh m hb ha
  obtain ⟨w, hw, hwb⟩ := powerMono (S.joint_nonnegative hh zero_le_one) hm hy
  refine ⟨w, hw, hwb.trans (hyb.trans ?_)⟩
  change (2:ℝ)^m * (‖b‖ + ‖a‖) ≤ (2:ℝ)^m * (C * 2) * ‖z‖
  rw [add_comm ‖b‖, mul_assoc, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left (hab.trans
    (mul_le_mul_of_nonneg_left (add_le_add hnb heb) hC.le)) (by positivity)

theorem sum (hu : JointOrders (S.fock h) U) (hh : 0 < h) :
    GraphControl (S.jointEnergy h 1) U ∧ GraphControl (S.jointEnergy h 1) U.symm :=
  ⟨joined hh hu.1, joined hh hu.2⟩

end QG.Scalar.Integration.JointOrders
