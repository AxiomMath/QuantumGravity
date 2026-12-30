import QG.Scalar.Integration.Placement.RegisteredCountOccupied
import QG.Scalar.Integration.Emission.RegisteredCountOpening

/-! The occupied and clock maps fix vectors orthogonal to their physical levels. -/

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH Witness Boson
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.MovingVacancyGeometry (defectReference)
open QG.Scalar.Binding.MovingCompatibility (NoScalarVacancyWaves inner_eq_zero_of_noScalarVacancy)
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding.OccupiedColumn.Reserve (column shifts occupy)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads)
open QG.Scalar.Microscopic.PhysicalClockFactor (Inputs Q unitary)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

set_option backward.isDefEq.respectTransparency false in
/-- The occupied map fixes a vector with no scalar-vacancy waves whose
moving projection and every late head vanish. -/
theorem laboratory_occupied {c : Constants} {x : Realized c} {N : ℕ} {C τ : ℝ}
    (D : QG.Scalar.Binding.OccupiedReserve x radiusCalibration N C τ)
    (A : ∀ a : Cell, Between x.H (QG.Scalar.Binding.OccupiedSynthesis.E c N a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    {Q : ℕ → Op x.H} (H : QG.Scalar.Binding.MovingPhysicalLevels.Heads x Q)
    (hCov : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := x) (n := N) A)
    (hQ : ∀ j, Canonical.EmissionCovariance.Data (x := x) (Q j))
    (hLate : QG.Scalar.Binding.MovingPhysicalLevels.HeadVacancyOrthogonal radiusCalibration .late
      (defectReference radiusCalibration) Q)
    {v : x.H.E} (hs : NoScalarVacancyWaves x v) (hzero : D.fixed.moving v = 0)
    (hZero : ∀ j, Q j v = 0) : occupy D A hA H hCov hQ hLate v = v := by
  let S := shifts D A hA H hCov hQ hLate
  let V := column D A hA H
  let price₀ := defectReference radiusCalibration
  change QG.Scalar.Binding.MovingCompletion.unitary S.completion v = v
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
      rw [QG.Scalar.Binding.OccupiedColumn.Reserve.split D A hA H j _, inner_add_left, hgood, zero_add]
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

/-- The clock map fixes a vector with no scalar-vacancy waves whose heads vanish. -/
theorem laboratory_clock {c : Constants} {x : Realized c} {S : PhysicalSources x}
    {E : FactorInputs S} {v : x.H.E} {f : Factors x}
    (hs : NoScalarVacancyWaves x v) (A : Inputs E f) (hQ : ∀ j, Q A j v = 0) : unitary A v = v := by
  have hRadial (j : ℕ) : (physicalLevels S true).level 0 j v = 0 := by
    apply apply_eq_zero_of_inner ((physicalLevels S true).projection 0 j).1
    exact fun w => inner_eq_zero_of_noScalarVacancy _ (physicalLevel_reads S true 0 j w) hs
  refine (QG.Scalar.Microscopic.PhysicalClockFactor.fixes_complement A v ?_).1
  intro j
  refine ⟨hQ j, ?_⟩
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right, inner_zero_right, QG.Scalar.Microscopic.PhysicalClockFactor.image_apply,
    ← A.targetHead j w, ← adjoint_inner_right,
    ((physicalLevels S true).projection 0 j).1.adjoint_eq, hRadial, inner_zero_right]

end QG.Scalar.Measurements.Laboratory
