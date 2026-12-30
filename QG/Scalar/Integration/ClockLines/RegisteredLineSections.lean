import QG.Scalar.Integration.ClockLines.RegisteredLineExtraction

/-! Read the screened line and recover the original coefficient sections. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.MovingProduct (Cell)
open Canonical.ReleasedColumn (JointIndex)
open QG.Scalar.Binding.OccupiedScreen (Carrier screen screen_ae screen_idempotent)
open QG.Scalar.Binding.OccupiedFourier (maskEvent maskEvent_measurable)
open QG.Scalar.Binding.OccupiedReindex (reindex_ae reorder_measurePreserving)
open QG.Scalar.Binding.MovingCellInternal (complement split)
open QG.Scalar.Binding.MovingReleaseFibre (extension)
open private retain_coe from QG.Canonical.BlackHoles.ResidualSlots
open private lineSection from QG.Scalar.Integration.ClockLines.RegisteredLineExtraction

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine) [SFinite μ]
    (S : Split x.H x.H x.H) (a : Cell) (b : ℝ)

local notation "base" => (volume : Measure (ℝ × Space3))
local notation "axis" => (μ.prod (volume : Measure ℝ))
local notation "joint" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))

private theorem lineSections_ae {P : JointIndex → Prop} (h : ∀ᵐ p ∂joint, P p) :
    ∀ᵐ z : ℝ × Space3 ∂base, ∀ᵐ e : Front.Fine × ℝ ∂axis,
      P (e.1, z.1, e.2, z.2) :=
  Measure.ae_ae_of_ae_prod ((reorder_measurePreserving μ).quasiMeasurePreserving.ae h)

private theorem lineSection_reindex_ae (u : Carrier x μ) :
    ∀ᵐ z : ℝ × Space3 ∂base, ∀ᵐ e : Front.Fine × ℝ ∂axis,
      a.phase b z.1 • lineSection x μ S a b u z e =
        screen x S a μ (lineMask x μ a u) (e.1, z.1, e.2, z.2) :=
  reindex_ae μ x.H a b (screen x S a μ (lineMask x μ a u))

/-- Reinstating the signed phase reads the travelling projection on the joint cell event. -/
theorem lineSection_ae (u : Carrier x μ) :
    ∀ᵐ z : ℝ × Space3 ∂base, ∀ᵐ e : Front.Fine × ℝ ∂axis,
      a.phase b z.1 • lineSection x μ S a b u z e =
        if e.1.1.1 = a.dyad ∧ a.good z.1 e.2 then
          S.right.pull (QG.Scalar.Binding.OccupiedTravel.cut x a z.1 z.2) (u (e.1, z.1, e.2, z.2))
        else 0 := by
  let m := lineMask x μ a u
  have hm : m =ᵐ[joint] (maskEvent a).indicator u :=
    retain_coe (x := x) (maskEvent_measurable a) u
  filter_upwards [lineSection_reindex_ae x μ S a b u,
    lineSections_ae μ (screen_ae x S a μ m), lineSections_ae μ hm] with z hval hscreen hmask
  filter_upwards [hval, hscreen, hmask] with e hval hscreen hmask
  change screen x S a μ m (e.1, z.1, e.2, z.2) =
    S.right.pull (QG.Scalar.Binding.OccupiedTravel.cut x a z.1 z.2) (m (e.1, z.1, e.2, z.2)) at hscreen
  change m (e.1, z.1, e.2, z.2) = (maskEvent a).indicator u (e.1, z.1, e.2, z.2) at hmask
  rw [hval, hscreen, hmask]
  by_cases h : e.1.1.1 = a.dyad ∧ a.good z.1 e.2
  · rw [Set.indicator_of_mem (show (e.1, z.1, e.2, z.2) ∈ maskEvent a from h), ite_eq_left h]
  · rw [Set.indicator_of_notMem (show (e.1, z.1, e.2, z.2) ∉ maskEvent a from h),
      ite_eq_right h, map_zero]

/-- The section stays in the range of the travelling projection on the right residual leg. -/
theorem lineSection_fixed (u : Carrier x μ) :
    ∀ᵐ z : ℝ × Space3 ∂base,
      (S.right.pull (QG.Scalar.Binding.OccupiedTravel.cut x a z.1 z.2)).compLpL 2 axis
        (lineSection x μ S a b u z) = lineSection x μ S a b u z := by
  let v := screen x S a μ (lineMask x μ a u)
  have hv : ∀ᵐ p : JointIndex ∂joint,
      S.right.pull (QG.Scalar.Binding.OccupiedTravel.cut x a p.2.1 p.2.2.2) (v p) = v p := by
    have h := screen_ae x S a μ v
    rw [show screen x S a μ v = v from screen_idempotent x S a μ (lineMask x μ a u)] at h
    exact h.symm
  filter_upwards [lineSection_reindex_ae x μ S a b u, lineSections_ae μ hv] with z hval hfix
  let P := S.right.pull (QG.Scalar.Binding.OccupiedTravel.cut x a z.1 z.2)
  apply Lp.ext
  filter_upwards [P.coeFn_compLpL (lineSection x μ S a b u z), hval, hfix] with e he hval hfix
  change (P.compLpL 2 axis (lineSection x μ S a b u z)) e = P (lineSection x μ S a b u z e) at he
  change a.phase b z.1 • lineSection x μ S a b u z e = v (e.1, z.1, e.2, z.2) at hval
  change P (v (e.1, z.1, e.2, z.2)) = v (e.1, z.1, e.2, z.2) at hfix
  rw [he]
  apply smul_right_injective x.H.E (show a.phase b z.1 ≠ 0 from Complex.exp_ne_zero _)
  change a.phase b z.1 • P (lineSection x μ S a b u z e) = a.phase b z.1 • lineSection x μ S a b u z e
  rw [← P.map_smul, hval, hfix]

/-- On a live band currying the packed coefficient recovers the fibre adjoint. -/
theorem lineCoefficient_curry {N : ℕ} (read : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 axis)
    (first : ℕ) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty) (u : Carrier x μ) :
    ∀ᵐ z ∂base,
      QG.Scalar.Binding.MovingCellSections.curry x (lineCoefficient x μ S a b read first u) z =
        (extension (split x.H N) S read).toContinuousLinearMap.adjoint (lineSection x μ S a b u z) := by
  let E := (extension (split x.H N) S read).toContinuousLinearMap.adjoint
  let V := E.compLpL 2 base (lineSection x μ S a b u)
  have hRead : ∀ᵐ z ∂base, V z = E (lineSection x μ S a b u z) := E.coeFn_compLpL _
  have hFix : ∀ᵐ z : ℝ × Space3 ∂base,
      (split x.H N).left.pull (QG.Scalar.Binding.OccupiedTravel.cut x a z.1 z.2) (V z) = V z := by
    filter_upwards [hRead, lineSection_fixed x μ S a b u] with z hz hs
    rw [hz]
    exact QG.Scalar.Binding.OccupiedAxes.adjoint_fixed (split x.H N) S read (QG.Scalar.Binding.OccupiedTravel.cut x a z.1 z.2)
      (QG.Scalar.Binding.OccupiedTravel.project x a z.1 z.2).isSelfAdjoint _ hs
  have hPack : QG.Scalar.Binding.MovingCellSections.curry x (lineCoefficient x μ S a b read first u) = V :=
    QG.Scalar.Binding.OccupiedPack.curry_pack x a first N V hfirst hband hFix
  rw [hPack]
  exact hRead

end QG.Scalar.Integration.RegisteredClockBlocks
