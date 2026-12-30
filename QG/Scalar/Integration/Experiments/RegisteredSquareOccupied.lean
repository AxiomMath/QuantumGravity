import QG.Scalar.Integration.Experiments.RegisteredSquareCap
import QG.Scalar.Integration.Experiments.RegisteredMarkedOccupied

/-! At a fixed square cap, the full occupied unitary fixes the common
complement of the marked moving rows and the late heads. -/

noncomputable section

open Filter ContinuousLinearMap
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Integration.SquareCap

open ScalarModel ScalarModel.BH Witness Boson QG.Scalar.Binding
open Canonical.MovingProduct (Cell)
open OccupiedSynthesis (E)
open OccupiedColumn.Reserve (column)
open MovingVacancyGeometry (defectReference oldWindow_price lateWindow_price)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private level_zero_of_head_zero from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

section Reserve

variable {c : Constants} {x : Realized c} {N : ℕ} {C τ R : ℝ}
    (D : OccupiedReserve x radiusCalibration N C τ)
    (A : ∀ a : Cell, Between x.H (E c N a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (cells : Finset Cell),
      ∑ a ∈ cells, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q) {v : x.H.E}

local notation "V" => column D A hA H
local notation "price" => defectReference radiusCalibration

set_option backward.isDefEq.respectTransparency false in
private theorem occupied_of_prices
    (L : MovingPhysicalInstallation.Data radiusCalibration (OccupiedBlocks.oldProjector V) Q price)
    (hR : 0 ≤ R) (hPrice : ∀ j ≥ N, 10 * R ≤ price j) (hLatePrice : ∀ j ≥ N, 10 * R ≤ r j)
    (hv : SquareCap x R v) (hMoving : D.fixed.moving v = 0)
    (hQ : ∀ j, Q j v = 0) (hBefore : ∀ j < N, Q j = 0) :
    MovingCompletion.unitary L.completion v = v := by
  have hGood (j : ℕ) (w : x.H.E) :
      ⟪OccupiedSynthesis.Reserve.good D A hA j (Q j w), v⟫_ℂ = 0 := by
    rw [← (OccupiedColumn.Reserve.separate D A hA H j w).2,
      ← D.fixed.moving.adjoint_inner_right, D.fixed.project.1.adjoint_eq, hMoving, inner_zero_right]
  have hOldHead (j : ℕ) : L.old.level 0 j = OccupiedBlocks.oldProjector V j :=
    MovingPhysicalLevels.head_eq radiusCalibration .old price L.oldHeads L.oldApart j
  have hLateHead (j : ℕ) : L.late.level 0 j = Q j :=
    MovingPhysicalLevels.head_eq radiusCalibration .late price L.lateHeads L.lateApart j
  apply MovingCompletion.fixes_outside L.completion
  · intro d j
    change L.old.level d j v = 0
    by_cases hj : j < N
    · have hs : (V j).second = 0 := by
        have he : (V j).second * Q j = (V j).second := (V j).second_supported
        rw [hBefore j hj, mul_zero] at he
        exact he.symm
      have hh : L.old.level 0 j = 0 := by
        rw [hOldHead, OccupiedBlocks.oldProjector, hs, zero_mul]
      let chain := L.old.chain
        (MovingPhysicalLevels.physicalIntertwining radiusCalibration .old price L.oldHeads L.oldApart)
      rw [show L.old.level d j = 0 from level_zero_of_head_zero chain j hh d, zero_apply]
    · apply apply_eq_zero_of_inner (L.old.projection d j).1
      intro w
      have hp := hPrice j (le_of_not_gt hj)
      cases d with
      | zero =>
        rw [hOldHead]
        change ⟪(V j).second ((V j).second.adjoint w), v⟫_ℂ = 0
        rw [OccupiedColumn.Reserve.split D A hA H j _, inner_add_left, hGood, zero_add]
        exact hv.vacancy hR (fun _ he => hp.trans he.1)
          (OccupiedBank.reads radiusCalibration H j _)
      | succ d =>
        exact hv.vacancy hR (fun _ he => hp.trans (oldWindow_price radiusCalibration (j := j) he).1)
          (MovingPhysicalLevels.reads radiusCalibration .old price L.oldHeads L.oldApart j d w)
  · intro d j
    change L.late.level d j v = 0
    by_cases hj : j < N
    · have hh : L.late.level 0 j = 0 := (hLateHead j).trans (hBefore j hj)
      let chain := L.late.chain
        (MovingPhysicalLevels.physicalIntertwining radiusCalibration .late price L.lateHeads L.lateApart)
      rw [show L.late.level d j = 0 from level_zero_of_head_zero chain j hh d, zero_apply]
    · cases d with
      | zero => rw [hLateHead, hQ]
      | succ d =>
        apply apply_eq_zero_of_inner (L.late.projection (d + 1) j).1
        intro w
        exact hv.vacancy hR
          (fun _ he => (hLatePrice j (le_of_not_gt hj)).trans (lateWindow_price (j := j) he).1)
          (MovingPhysicalLevels.reads radiusCalibration .late price L.lateHeads L.lateApart j d w)

end Reserve

set_option backward.isDefEq.respectTransparency false in
/-- The floor depends only on the square cap. The dormant dyads have zero
heads and hence zero successor levels, including the old defect column. -/
theorem eventually_occupied (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {τ : ℝ}
      {S : PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
      (T : PrivateBinding.Table S N) (O : RegisteredReserveInputs (.marked T)) {v : completedHilbert.E},
      SquareCap (elementaryInputs c).witness R v →
      T.fixed.moving v = 0 → (∀ j, O.Q j v = 0) → (∀ j < N, O.Q j = 0) →
      O.occupied.map v = v := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨first, hFirst⟩ := eventually_atTop.mp (hr.eventually_ge_atTop (40 * R))
  filter_upwards [eventually_ge_atTop first] with N hN c τ S T O v hv hMoving hQ hBefore
  have hPrice (j : ℕ) (hj : N ≤ j) : 10 * R ≤ defectReference radiusCalibration j :=
    (show 10 * R ≤ r j / 4 by linarith only [hFirst j (hN.trans hj)]).trans
      (OccupiedBank.reference_lower radiusCalibration j)
  have hLatePrice (j : ℕ) (hj : N ≤ j) : 10 * R ≤ r j := by
    linarith only [hR, hFirst j (hN.trans hj)]
  let D : OccupiedReserve (elementaryInputs c).witness radiusCalibration N S.C τ := .marked T
  let L := OccupiedColumn.Reserve.shifts D O.analyse O.budget O.heads O.actions O.covariance O.lateApart
  have hU : O.occupied.map = MovingCompletion.unitary L.completion := rfl
  rw [hU]
  exact occupied_of_prices D O.analyse O.budget O.heads L hR hPrice hLatePrice hv hMoving hQ hBefore

end QG.Scalar.Integration.SquareCap
