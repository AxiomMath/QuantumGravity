import QG.Scalar.Integration.Splitting.RegisteredCommonAction
import QG.Scalar.Integration.Splitting.RegisteredGroups
import QG.Scalar.Fields.Occupation.FockBlocks
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectionLinear
import QG.Scalar.Scattering.RadialRegistration

/-! Take the complete adjoint before projecting on rotations, scalar
parity and the odd momentum mate. The complex coefficients enter before
the projection. The resulting signed action passes to norm sums. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Fields Boson Scattering
open Scattering.RadialRegistration (base)
open private countSpatial from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private fieldAction_normLimit from QG.Scalar.Integration.Splitting.RegisteredCommonAction

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

theorem slow_symmetry_add (U V : Op completedHilbert) :
    wickVertexDyadic_physicalSymmetry completedSectors (U + V) =
      wickVertexDyadic_physicalSymmetry completedSectors U +
      wickVertexDyadic_physicalSymmetry completedSectors V := by
  rw [← sub_eq_iff_eq_add, ← wickVertexDyadic_physicalSymmetry_sub, add_sub_cancel_right]

/-- Symmetrization of one complete upward row. -/
def slowSigned (U : Op completedHilbert) : Op completedHilbert :=
  wickVertexDyadic_physicalSymmetry completedSectors (U + U.adjoint)

private theorem slowSigned_add (U V : Op completedHilbert) :
    slowSigned (U + V) = slowSigned U + slowSigned V := by
  unfold slowSigned
  rw [map_add, add_add_add_comm U V, slow_symmetry_add]

private theorem slowSigned_continuous : Continuous slowSigned := by
  have hs : LipschitzWith 1 (wickVertexDyadic_physicalSymmetry completedSectors) := by
    apply LipschitzWith.of_dist_le_mul
    intro T U
    rw [dist_eq_norm, dist_eq_norm, ← wickVertexDyadic_physicalSymmetry_sub, NNReal.coe_one, one_mul]
    exact wickVertexDyadic_symmetryProjection_norm completedSectors _ _ _ _
  exact hs.continuous.comp (continuous_id.add ContinuousLinearMap.adjoint.continuous)

/-- Spatial commutation and the signed split test for every complex
multiple of an upward block. -/
def slowActions (c : Constants) : Submodule ℂ (Op completedHilbert) where
  carrier := {U | (∀ y, Commute U (unitaryOp (countSpatial completedSectors c.hbar y))) ∧
    ∀ (z : ℂ) (n : ℕ) (out : Bool),
      FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
        (slowSigned (z • U) * particleCut completedSectors n)}
  zero_mem' := by
    refine ⟨fun _ => Commute.zero_left _, ?_⟩
    have hz : slowSigned 0 = 0 := by
      have h := slowSigned_add 0 0
      rw [add_zero] at h
      exact (add_left_cancel (show slowSigned 0 + slowSigned 0 = slowSigned 0 + 0 from
        h.symm.trans (add_zero _).symm))
    intro z n out u _
    simp only [smul_zero, hz, zero_mul]
    exact (fieldClose out (groupFamilies (base c))).zero_mem
  add_mem' := by
    intro A B hA hB
    refine ⟨fun y => (hA.1 y).add_left (hB.1 y), fun z n out => ?_⟩
    rw [smul_add, slowSigned_add, add_mul]
    exact (hA.2 z n out).add (hB.2 z n out)
  smul_mem' := by
    intro a U hU
    refine ⟨fun y => (hU.1 y).smul_left a, fun z n out => ?_⟩
    rw [smul_smul]
    exact hU.2 (z*a) n out

theorem slowActions_hasSum {c : Constants} {ι : Type*} {U : ι → Op completedHilbert}
    {T : Op completedHilbert} (h : HasSum U T) (hU : ∀ i, U i ∈ slowActions c) :
    T ∈ slowActions c := by
  have hF (s : Finset ι) : ∑ i ∈ s, U i ∈ slowActions c :=
    (slowActions c).sum_mem fun i _ => hU i
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, U i) atTop (𝓝 T) := h
  constructor
  · intro y
    let V := unitaryOp (H := completedHilbert) (countSpatial completedSectors c.hbar y)
    exact tendsto_nhds_unique (ht.mul_const V)
      ((ht.const_mul V).congr fun s => ((hF s).1 y).eq.symm)
  · intro z n out
    have hS := (slowSigned_continuous.tendsto _).comp (ht.const_smul z)
    exact fieldAction_normLimit (hS.mul_const (particleCut completedSectors n))
      (fun s => (hF s).2 z n out) (fun _ hu => fieldFamilies_bounded hu)

end QG.Scalar.Integration.RegisteredSplitting
