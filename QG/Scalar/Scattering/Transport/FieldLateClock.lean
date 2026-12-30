import QG.Scalar.Scattering.Transport.FieldCutLevels
import QG.Canonical.BlackHoles.ClockChart

/-! Pulling the scalar cut action of the total clock range back to the late heads. -/

noncomputable section

open ContinuousLinearMap
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.BH.IdleLaw (Placement Table)
open scoped Topology

namespace QG.Scalar.Scattering

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

/-- The closed span of the full clock blocks at and above the schedule floor. -/
def fieldClockRange (d : QG.Canonical.BH.HighClock x f J) : Submodule ℂ x.H.E :=
  (⨆ j : {j : ℕ // d.s.floor ≤ j}, (d.put j).toContinuousLinearMap.range).topologicalClosure

instance fieldClockRange_completeSpace (d : QG.Canonical.BH.HighClock x f J) :
    CompleteSpace (fieldClockRange d) := by
  unfold fieldClockRange
  infer_instance

/-- An orthogonal level sum inherits the tests from a closed subspace that
contains the transported levels, provided the transport displacement is tested. -/
theorem FieldCutAction.levelSum_of_unitary_range {ι : Type} (Q : ι → Op x.H)
    (hQ : ∀ j, Body.project (Q j)) (hApart : Pairwise fun i j => Q i * Q j = 0)
    (U : Unitary x.H x.H) (K : Submodule ℂ x.H.E) [CompleteSpace K]
    (hK : FieldCutAction x K.starProjection) (hU : FieldCutAction x (unitaryOp U - 1))
    (hRange : ∀ j v, U (Q j v) ∈ K) : FieldCutAction x (fieldCutLevelSum Q) := by
  let P := fieldCutLevelSum Q
  have hClosed : IsClosed (K : Set x.H.E) :=
    (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace K)).isClosed
  have hImage (v : x.H.E) : U (P v) ∈ K :=
    hClosed.mem_of_tendsto ((fieldCutLevelSum_hasSum Q hQ hApart v).mapL (unitaryOp U))
      (.of_forall fun s => K.sum_mem fun j _ => hRange j v)
  have hFix : K.starProjection * (unitaryOp U * P) = unitaryOp U * P := by
    apply ContinuousLinearMap.ext
    intro v
    exact K.starProjection_eq_self_iff.mpr (hImage v)
  have hTest : FieldCutAction x (unitaryOp U * P) := by
    simpa only [hFix] using hK.mul (unitaryOp U * P)
  simpa only [sub_mul, one_mul, sub_sub_cancel] using hTest.sub (hU.mul P)

variable {w : Field x} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p} {T : Table B}

/-- The full late level sum has the scalar cut action whenever the clock
range projection and the binding and placement displacements have it. -/
theorem FieldCutAction.lateClock (D : Placement M T)
    (hclock : FieldCutAction x (fieldClockRange B.clock).starProjection)
    (hbind : FieldCutAction x (unitaryOp f.binding - 1))
    (hplace : FieldCutAction x (unitaryOp f.placement - 1)) :
    FieldCutAction x (fieldCutLevelSum D.Q) := by
  let U := f.binding.trans f.placement
  have hU : FieldCutAction x (unitaryOp U - 1) := by
    have hEq : unitaryOp U = unitaryOp f.placement * unitaryOp f.binding := rfl
    simpa only [hEq, sub_mul, one_mul, sub_add_sub_cancel] using
      (hplace.mul (unitaryOp f.binding)).add hbind
  refine FieldCutAction.levelSum_of_unitary_range D.Q D.late D.apart U
    (fieldClockRange B.clock) hclock hU ?_
  intro j v
  rw [D.fullLate, QG.Canonical.LateRanges.lateBlock]
  by_cases hj : B.clock.s.floor ≤ j
  · rw [ite_eq_left hj]
    change f.placement (f.binding (f.binding.symm (f.placement.symm _))) ∈ _
    rw [f.binding.apply_symm_apply, f.placement.apply_symm_apply]
    exact Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem ⟨j,hj⟩ ⟨_, rfl⟩)
  · rw [ite_eq_right hj, map_zero]
    exact (fieldClockRange B.clock).zero_mem

end QG.Scalar.Scattering
