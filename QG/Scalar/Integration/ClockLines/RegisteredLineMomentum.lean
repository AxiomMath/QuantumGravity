import QG.Scalar.Integration.ClockLines.RegisteredLineSections
import QG.Scalar.Integration.ClockLines.RegisteredLineAxes
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMomentum

/-! The screened line coefficient carries the original total-momentum cut. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory QG.Recognition
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.MovingProduct (Cell)
open Canonical.ReleasedColumn (JointIndex)
open QG.Scalar.Binding.OccupiedScreen (Carrier)
open QG.Scalar.Binding.MovingCellInternal (complement internal split)
open QG.Scalar.Binding.MovingReleaseFibre (extension)
open private lineSection from QG.Scalar.Integration.ClockLines.RegisteredLineExtraction
open private lineSections_ae from QG.Scalar.Integration.ClockLines.RegisteredLineSections
open private curryIsometry from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack
open private right_pull_commute from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMomentum
open private shifted_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine) [IsFiniteMeasure μ]
    (S : Split x.H x.H x.H) (a : Cell) (b : ℝ)

local notation "base" => (volume : Measure (ℝ × Space3))
local notation "axis" => (μ.prod (volume : Measure ℝ))
local notation "joint" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))

private theorem lineSection_momentum (u u' : Carrier x μ) {U : Set Space3} (hU : MeasurableSet U)
    (hu : ∀ᵐ p : JointIndex ∂joint,
      u' p = S.right.pull (QG.Scalar.Binding.RowMomentum.cut x ((p.2.2.2 + ·) ⁻¹' U)) (u p)) :
    ∀ᵐ z : ℝ × Space3 ∂base,
      lineSection x μ S a b u' z =
        (S.right.pull (QG.Scalar.Binding.RowMomentum.cut x ((z.2 + ·) ⁻¹' U))).compLpL
          2 axis (lineSection x μ S a b u z) := by
  filter_upwards [lineSection_ae x μ S a b u, lineSection_ae x μ S a b u', lineSections_ae μ hu]
    with z hOriginal hCut hCharge
  let A := S.right.pull (QG.Scalar.Binding.OccupiedTravel.cut x a z.1 z.2)
  let Q := S.right.pull (QG.Scalar.Binding.RowMomentum.cut x ((z.2 + ·) ⁻¹' U))
  have hComm : Commute A Q := right_pull_commute S
    (QG.Scalar.Binding.OccupiedMomentum.travel_cut_commute x a z.1 z.2 (shifted_measurable z.2 hU))
  apply Lp.ext
  filter_upwards [hOriginal, hCut, hCharge, Q.coeFn_compLpL (lineSection x μ S a b u z)]
    with e hp hp' he hQ
  change a.phase b z.1 • lineSection x μ S a b u z e =
    (if e.1.1.1 = a.dyad ∧ a.good z.1 e.2 then A (u (e.1, z.1, e.2, z.2)) else 0) at hp
  change a.phase b z.1 • lineSection x μ S a b u' z e =
    (if e.1.1.1 = a.dyad ∧ a.good z.1 e.2 then A (u' (e.1, z.1, e.2, z.2)) else 0) at hp'
  change u' (e.1, z.1, e.2, z.2) = Q (u (e.1, z.1, e.2, z.2)) at he
  change (Q.compLpL 2 axis (lineSection x μ S a b u z)) e = Q (lineSection x μ S a b u z e) at hQ
  rw [hQ]
  apply smul_right_injective x.H.E (show a.phase b z.1 ≠ 0 from Complex.exp_ne_zero _)
  change a.phase b z.1 • lineSection x μ S a b u' z e =
    a.phase b z.1 • Q (lineSection x μ S a b u z e)
  rw [← Q.map_smul, hp', hp, he]
  by_cases hg : e.1.1.1 = a.dyad ∧ a.good z.1 e.2
  · simp only [ite_eq_left hg]
    exact DFunLike.congr_fun hComm.eq _
  · simp only [ite_eq_right hg, map_zero]

/-- The charged joint input gives the total-momentum cut of the packed coefficient. -/
theorem lineCoefficient_momentum {N : ℕ} (read : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 axis)
    (first : ℕ) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (u u' : Carrier x μ) {U : Set Space3} (hU : MeasurableSet U)
    (hu : ∀ᵐ p : JointIndex ∂joint,
      u' p = S.right.pull (QG.Scalar.Binding.RowMomentum.cut x ((p.2.2.2 + ·) ⁻¹' U)) (u p)) :
    lineCoefficient x μ S a b read first u' =
      QG.Scalar.Binding.MovingAttachmentMomentum.input hU (lineCoefficient x μ S a b read first u) := by
  let v := lineCoefficient x μ S a b read first u
  let v' := lineCoefficient x μ S a b read first u'
  let E := (extension (split x.H N) S read).toContinuousLinearMap.adjoint
  apply (curryIsometry x a first N).injective
  change QG.Scalar.Binding.MovingCellSections.curry x v' =
    QG.Scalar.Binding.MovingCellSections.curry x (QG.Scalar.Binding.MovingAttachmentMomentum.input hU v)
  apply Lp.ext
  filter_upwards [lineCoefficient_curry x μ S a b read first hfirst hband u,
    lineCoefficient_curry x μ S a b read first hfirst hband u', lineSection_momentum x μ S a b u u' hU hu,
    QG.Scalar.Binding.MovingAttachmentMomentum.curry_input x hU v] with z hv hv' hs hc
  change QG.Scalar.Binding.MovingCellSections.curry x v' z =
    QG.Scalar.Binding.MovingCellSections.curry x (QG.Scalar.Binding.MovingAttachmentMomentum.input hU v) z
  apply lp.ext
  funext i
  let Q := QG.Scalar.Binding.RowMomentum.cut x ((z.2 + ·) ⁻¹' U)
  let eval (t : (internal x.H N).E) := t i
  change QG.Scalar.Binding.MovingCellSections.curry x v z = E (lineSection x μ S a b u z) at hv
  change QG.Scalar.Binding.MovingCellSections.curry x v' z = E (lineSection x μ S a b u' z) at hv'
  calc
    _ = E (lineSection x μ S a b u' z) i := congrArg eval hv'
    _ = Q (E (lineSection x μ S a b u z) i) := by
      rw [hs]
      exact lineAxis_cut x μ S read Q
        (QG.Scalar.Binding.RowMomentum.cut_projection x (shifted_measurable z.2 hU)).isSelfAdjoint _ i
    _ = _ := by
      rw [hc i, hv]
      rfl

end QG.Scalar.Integration.RegisteredClockBlocks
