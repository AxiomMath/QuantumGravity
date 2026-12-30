import QG.Scalar.Integration.Placement.RegisteredCountRows
import QG.Scalar.Integration.Placement.RegisteredOccupiedInputs

/-! An excess-count wave is orthogonal to all initial and subsequent
levels of the occupied shifts. This includes the scalar norm left
over by the original cell analysis. -/

noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Integration.ExcessCount

open ScalarModel ScalarModel.BH Witness Boson
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.MovingVacancyGeometry (defectReference)
open QG.Scalar.Binding.MovingCompatibility (inner_eq_zero_of_noScalarVacancy)
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding.OccupiedSynthesis (E)
open QG.Scalar.Binding.OccupiedColumn.Reserve (column shifts occupy)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

section Reserve

variable {c : Constants} {x : Realized c} {N m : ℕ} {C τ K : ℝ}
    (D : QG.Scalar.Binding.OccupiedReserve x radiusCalibration N C τ)
    (A : ∀ a : Cell, Between x.H (E c N a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    {Q : ℕ → Op x.H} (H : QG.Scalar.Binding.MovingPhysicalLevels.Heads x Q)
    (hCov : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := x) (n := N) A)
    (hQ : ∀ j, Canonical.EmissionCovariance.Data (x := x) (Q j))
    (hLate : QG.Scalar.Binding.MovingPhysicalLevels.HeadVacancyOrthogonal radiusCalibration .late
      (defectReference radiusCalibration) Q)
    {v : x.H.E}

local notation "V" => column D A hA H
local notation "price₀" => defectReference radiusCalibration

set_option backward.isDefEq.respectTransparency false in
private theorem occupied_on_shifts
    (S : QG.Scalar.Binding.MovingPhysicalInstallation.Data radiusCalibration
      (QG.Scalar.Binding.OccupiedBlocks.oldProjector (column D A hA H)) Q (defectReference radiusCalibration))
    (U : Unitary x.H x.H) (hU : U = QG.Scalar.Binding.MovingCompletion.unitary S.completion)
    (hv : ExcessCount x m K v) (hm : 5 ≤ m)
    (hK : 1 / rowSlope c ^ m ≤ K) (h6 : 6 ≤ K) (hZero : ∀ j, Q j v = 0) :
    U v = v := by
  rw [hU]
  have hs := hv.noVacancy h6
  have hzero := hv.reserveMoving D hm hK
  have hgood (j : ℕ) (w : x.H.E) :
      ⟪QG.Scalar.Binding.OccupiedSynthesis.Reserve.good D A hA j w, v⟫_ℂ = 0 := by
    let u := QG.Scalar.Binding.OccupiedSynthesis.Reserve.good D A hA j w
    calc
      _ = ⟪D.fixed.moving u, v⟫_ℂ := congrArg (fun z => ⟪z, v⟫_ℂ)
        (QG.Scalar.Binding.OccupiedSynthesis.Reserve.good_moving D A hA j w).symm
      _ = ⟪u, D.fixed.moving.adjoint v⟫_ℂ :=
        (D.fixed.moving.adjoint_inner_right u v).symm
      _ = 0 := by rw [D.fixed.project.1.adjoint_eq, hzero, inner_zero_right]
  apply QG.Scalar.Binding.MovingCompletion.fixes_outside S.completion
  · intro d j
    apply apply_eq_zero_of_inner (S.old.projection d j).1
    intro w
    cases d with
    | zero =>
      rw [QG.Scalar.Binding.MovingPhysicalLevels.head_eq radiusCalibration .old price₀ S.oldHeads S.oldApart]
      change ⟪(V j).second ((V j).second.adjoint w), v⟫_ℂ = 0
      rw [QG.Scalar.Binding.OccupiedColumn.Reserve.split D A hA H j _,
        inner_add_left, hgood, zero_add]
      exact inner_eq_zero_of_noScalarVacancy _ (QG.Scalar.Binding.OccupiedBank.reads radiusCalibration H j _) hs
    | succ d =>
      exact inner_eq_zero_of_noScalarVacancy _
        (QG.Scalar.Binding.MovingPhysicalLevels.reads radiusCalibration .old price₀ S.oldHeads S.oldApart j d w) hs
  · intro d j
    cases d with
    | zero =>
      change S.late.level 0 j v = 0
      rw [QG.Scalar.Binding.MovingPhysicalLevels.head_eq radiusCalibration .late price₀ S.lateHeads S.lateApart]
      exact hZero j
    | succ d =>
      apply apply_eq_zero_of_inner (S.late.projection (d+1) j).1
      exact fun w => inner_eq_zero_of_noScalarVacancy _
        (QG.Scalar.Binding.MovingPhysicalLevels.reads radiusCalibration .late price₀ S.lateHeads S.lateApart j d w) hs

/-- The occupied unitary of the selected reserve acts as the identity
on an excess-count wave killed by every late head. -/
theorem reserveOccupied (hv : ExcessCount x m K v) (hm : 5 ≤ m)
    (hK : 1 / rowSlope c ^ m ≤ K) (h6 : 6 ≤ K) (hZero : ∀ j, Q j v = 0) :
    occupy D A hA H hCov hQ hLate v = v :=
  occupied_on_shifts D A hA H (shifts D A hA H hCov hQ hLate)
    (occupy D A hA H hCov hQ hLate) rfl hv hm hK h6 hZero

end Reserve

variable {c : Constants} {N m : ℕ} {C τ K : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness radiusCalibration N C τ}
    (O : RegisteredOccupiedInputs D) {v : completedHilbert.E}

set_option maxHeartbeats 450000 in
theorem occupied (hv : ExcessCount (elementaryInputs c).witness m K v) (hm : 5 ≤ m)
    (hK : 1 / rowSlope c ^ m ≤ K) (h6 : 6 ≤ K) (hQ : ∀ j, O.Q j v = 0) :
    O.occupied.map v = v := by
  let S := QG.Scalar.Binding.OccupiedColumn.shifts D O.analyse O.budget O.heads O.actions O.covariance O.lateApart
  have hU : O.occupied.map = QG.Scalar.Binding.MovingCompletion.unitary S.completion := rfl
  exact occupied_on_shifts (.original D) O.analyse O.budget O.heads S O.occupied.map hU hv hm hK h6 hQ

end QG.Scalar.Integration.ExcessCount
