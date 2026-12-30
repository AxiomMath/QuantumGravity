import QG.Scalar.Laboratory.Communication.Controllers.NormalSymbol
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals

/-! Restrict the energy graph operator to the same joint graph input, before
taking the cutoff limit. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem jointRestriction {H : Hilbert} (S : Sectors H) (c : Constants) :
    ∃ P : Op H, ‖P‖ ≤ 1 ∧ ∀ v,
      graphInverse (S.fock c.hbar).energy 3 (P v) = graphInverse (S.jointEnergy c.hbar 1) 3 v := by
  let E := (S.fock c.hbar).energy
  let J := S.jointEnergy c.hbar 1
  let I := graphInverse J 3
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hMarginal (v : H.E) : E.graphBound 3 (I v) ‖v‖ := by
    have hv : Graph (J.power 3) (I v) v := by
      simpa only [Nat.cast_ofNat] using (graphInverse_iff hJ 3 (I v) v).mpr rfl
    exact (QG.Scalar.Integration.JointOrders.marginals (S := S) c.quantum (by norm_num) hv).2
  let T := E.power 3
  let L := T.toFun.comp (I.toLinearMap.codRestrict T.domain fun v =>
    (hMarginal v).choose_spec.1.choose)
  have hGraph (v : H.E) : Graph T (I v) (L v) :=
    ⟨(hMarginal v).choose_spec.1.choose, rfl⟩
  have hBound (v : H.E) : ‖L v‖ ≤ 1 * ‖v‖ := by
    obtain ⟨w, hw, hn⟩ := hMarginal v
    rw [graphUnique (hGraph v) hw, one_mul]
    exact hn
  refine ⟨L.mkContinuous 1 hBound, L.mkContinuous_norm_le zero_le_one hBound, ?_⟩
  intro v
  change graphInverse E 3 (L v) = I v
  exact ((graphInverse_iff hE 3 _ _).mp (by simpa only [Nat.cast_ofNat] using hGraph v)).symm

end QG.Scalar.Measurements.Laboratory
