import QG.Scalar.Integration.ClockLines.RegisteredLineSections
import QG.Scalar.Integration.ClockLines.RegisteredLineAxes
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPackedMate

/-! Mate covariance of the screened line on the original fine-label law. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory QG.Recognition
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.MovingProduct (Cell)
open Canonical.ReleasedColumn (JointIndex)
open QG.Scalar.Binding.OccupiedScreen (Carrier)
open QG.Scalar.Binding.MovingCellInternal (Allowed basis complement split)
open QG.Scalar.Binding.MovingCellSections (curry)
open QG.Scalar.Binding.MovingGraphMate (baseNeg baseNeg_preserving)
open QG.Scalar.Binding.MovingReleaseFibre (extension)
open QG.Scalar.Binding.OccupiedSectionMate (right_cut_mate)
open private lineSection from QG.Scalar.Integration.ClockLines.RegisteredLineExtraction
open private lineSections_ae from QG.Scalar.Integration.ClockLines.RegisteredLineSections
open private curryIsometry from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack
open private baseNeg_baseNeg from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPackedMate

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine) [IsFiniteMeasure μ]
    (S : Split x.H x.H x.H)

local notation "base" => (volume : Measure (ℝ × Space3))
local notation "axis" => (μ.prod (volume : Measure ℝ))
local notation "joint" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))
local notation "mate" => x.θ.boundary.symmetry.mate

variable (a : Cell) (b : ℝ)

private theorem lineSection_mate (hpair : ∀ u t, mate (S.pair u t) = S.pair (mate u) (mate t))
    (u u' : Carrier x μ)
    (hu : ∀ᵐ p : JointIndex ∂joint, u' p = mate (u (p.1, p.2.1, p.2.2.1, -p.2.2.2))) :
    ∀ᵐ z : ℝ × Space3 ∂base, ∀ᵐ e ∂axis,
      lineSection x μ S a.mate b u' (baseNeg z) e = mate (lineSection x μ S a b u z e) := by
  let M := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
  have hNeg := baseNeg_preserving.quasiMeasurePreserving.ae (lineSection_ae x μ S a.mate b u')
  have hReflect := baseNeg_preserving.quasiMeasurePreserving.ae (lineSections_ae μ hu)
  filter_upwards [lineSection_ae x μ S a b u, hNeg, hReflect] with z hPos hNeg hReflect
  let A := S.right.pull (QG.Scalar.Binding.OccupiedTravel.cut x a z.1 z.2)
  let A' := S.right.pull (QG.Scalar.Binding.OccupiedTravel.cut x a.mate z.1 (-z.2))
  filter_upwards [hPos, hNeg, hReflect] with e hp hn hf
  change a.phase b z.1 • lineSection x μ S a b u z e =
    (if e.1.1.1 = a.dyad ∧ a.good z.1 e.2 then A (u (e.1, z.1, e.2, z.2)) else 0) at hp
  change a.mate.phase b z.1 • lineSection x μ S a.mate b u' (baseNeg z) e =
    (if e.1.1.1 = a.dyad ∧ a.good z.1 e.2 then A' (u' (e.1, z.1, e.2, -z.2)) else 0) at hn
  change u' (e.1, z.1, e.2, -z.2) = M (u (e.1, z.1, e.2, -(-z.2))) at hf
  rw [neg_neg] at hf
  apply smul_right_injective x.H.E (show a.mate.phase b z.1 ≠ 0 from Complex.exp_ne_zero _)
  change a.mate.phase b z.1 • lineSection x μ S a.mate b u' (baseNeg z) e =
    a.mate.phase b z.1 • M (lineSection x μ S a b u z e)
  have hPhase (v : x.H.E) : a.mate.phase b z.1 • M v = M (a.phase b z.1 • v) := by
    rw [a.phase_mate, map_smulₛₗ]
  rw [hn, hPhase, hp]
  by_cases he : e.1.1.1 = a.dyad ∧ a.good z.1 e.2
  · simp only [ite_eq_left he, hf]
    exact (right_cut_mate x S hpair a z.1 z.2 _).symm
  · simp only [ite_eq_right he, map_zero]

/-- The packed coefficient of the reflected joint input is the physical mate. -/
theorem lineCoefficient_mate {N : ℕ}
    (read read' : (complement N).E →ₗᵢ[ℂ] Lp x.H.E 2 axis)
    (hpair : ∀ u t, mate (S.pair u t) = S.pair (mate u) (mate t))
    (hread : ∀ i : Allowed N, ∀ᵐ e ∂axis, read' (basis N i) e = mate (read (basis N i) e))
    (first : ℕ) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty) (hN : 0 < N)
    (u u' : Carrier x μ)
    (hu : ∀ᵐ p : JointIndex ∂joint, u' p = mate (u (p.1, p.2.1, p.2.2.1, -p.2.2.2))) :
    lineCoefficient x μ S a.mate b read' first u' =
      QG.Scalar.Binding.MovingCellMate.input (lineCoefficient x μ S a b read first u) := by
  let v := lineCoefficient x μ S a b read first u
  let v' := lineCoefficient x μ S a.mate b read' first u'
  let E := (extension (split x.H N) S read).toContinuousLinearMap.adjoint
  let E' := (extension (split x.H N) S read').toContinuousLinearMap.adjoint
  have hv := lineCoefficient_curry x μ S a b read first hfirst hband u
  have hv' := lineCoefficient_curry x μ S a.mate b read' first hfirst hband u'
  have hmated : ∀ᵐ z : ℝ × Space3 ∂base,
      curry x v' (baseNeg z) = curry x (QG.Scalar.Binding.MovingCellMate.input v) (baseNeg z) := by
    filter_upwards [hv, baseNeg_preserving.quasiMeasurePreserving.ae hv',
      lineSection_mate x μ S a b hpair u u' hu, QG.Scalar.Binding.MovingCellMate.curry_input x hN v]
      with z hz hz' hs hc
    change curry x v z = E (lineSection x μ S a b u z) at hz
    change curry x v' (baseNeg z) = E' (lineSection x μ S a.mate b u' (baseNeg z)) at hz'
    change ∀ i : Allowed N, curry x (QG.Scalar.Binding.MovingCellMate.input v) (baseNeg z) i = mate (curry x v z i) at hc
    apply lp.ext
    funext i
    rw [hz', hc i, hz]
    exact lineAxis_mate x μ S read read' hpair hread _ _ hs i
  apply (curryIsometry x a.mate first N).injective
  change curry x v' = curry x (QG.Scalar.Binding.MovingCellMate.input v)
  apply Lp.ext
  filter_upwards [baseNeg_preserving.quasiMeasurePreserving.ae hmated] with z hz
  simpa only [baseNeg_baseNeg] using hz

end QG.Scalar.Integration.RegisteredClockBlocks
