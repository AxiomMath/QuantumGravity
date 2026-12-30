import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAnalysis
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRead
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMomentum
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedScalar
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPackedMate
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSpinCut
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSpinRead

/-! Assemble the four physical actions on the actual signed occupied analysis. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel hiding coefficient
open QG.ScalarModel.BH hiding analyse
open QG.Canonical.ClockEntry (blockMate)
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex Placement)
open scoped Classical

namespace QG.Scalar.Binding.OccupiedCovariance

open GlobalTableSpectrum (floor)
open MovingAttachmentRotation (restLift signedSpinEntry withMagnetic)
open MovingCellCoefficients (State)
open MovingCellInternal (Allowed basis)
open MovingCellSections (curry)
open MovingDigitSupply (digits digits_pos)
open MovingGraphMate (baseNeg baseNeg_preserving)
open MovingOldAnalysis (blockRead)
open OccupiedActions (AnalysisCovariance momentumPreimage momentumPreimage_measurable)
open OccupiedAnalysis (Ordered bandAxes analyse positive)
open OccupiedExtract (MeasureAxis coefficient)
open OccupiedFourier (JointMeasure signedTransform)
open OccupiedRead (analysis analysis_apply)
open OccupiedStopped (StoppedRows CoefficientsMeasurable)
open private curryIsometry from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

local notation "physicalMate" => x.θ.boundary.symmetry.mate
local notation "sign" => x.θ.boundary.symmetry.sign
local notation "volumeBase" => (volume : Measure (ℝ × Space3))

/-- Read the physical mate through binding, placement and the block adjoint. -/
theorem blockRead_mate (B : QG.Canonical.BH.System w f J F) (j : ℕ)
    (hj : B.clock.s.floor ≤ j) (v : x.H.E) :
    blockRead B.clock j (physicalMate v) = blockMate B.clock j (blockRead B.clock j v) := by
  have hBinding : Function.Commute f.binding physicalMate :=
    (f.symmetries f.binding (by simp)).2.2.1
  have hPlacement : Function.Commute f.placement physicalMate :=
    (f.symmetries f.placement (by simp)).2.2.1
  unfold blockRead
  rw [hBinding, hPlacement]
  exact ((B.clockEntry.reversal j hj).adjointMate _).symm

private theorem curry_zero {a : Cell} {first N : ℕ} :
    ∀ᵐ z ∂volumeBase, curry x (0 : State a c first N) z = 0 := by
  rw [map_zero]
  exact Lp.coeFn_zero _ _ _

private theorem eq_zero_of_curry {a : Cell} {first N : ℕ} (v : State a c first N)
    (hv : ∀ᵐ z ∂volumeBase, ∀ i : Allowed N, curry x v z i = 0) : v = 0 := by
  apply (curryIsometry x a first N).injective
  change curry x v = curry x (0 : State a c first N)
  apply Lp.ext
  filter_upwards [hv, curry_zero (x := x) (a := a) (first := first) (N := N)] with z hz hzero
  change curry x v z = curry x (0 : State a c first N) z
  rw [hzero]
  exact lp.ext (funext hz)

include x in
private theorem momentum_zero {a : Cell} {first N : ℕ} {S : Set Space3} (hS : MeasurableSet S) :
    MovingAttachmentMomentum.input hS (0 : State a c first N) = 0 := by
  apply eq_zero_of_curry (x := x)
  filter_upwards [MovingAttachmentMomentum.curry_input x hS (0 : State a c first N),
    curry_zero (x := x) (a := a) (first := first) (N := N)] with z hz hzero i
  rw [hzero] at hz
  exact (hz i).trans (map_zero _)

include x in
private theorem sign_zero {a : Cell} {first N : ℕ} :
    MovingAttachmentSign.input (0 : State a c first N) = 0 := by
  apply eq_zero_of_curry (x := x)
  filter_upwards [MovingAttachmentSign.curry_input x (0 : State a c first N),
    curry_zero (x := x) (a := a) (first := first) (N := N)] with z hz hzero i
  rw [hzero] at hz
  exact (hz i).trans (map_zero _)

include x in
private theorem mate_zero {a : Cell} {first N : ℕ} (hN : 0 < N) :
    MovingCellMate.input (0 : State a c first N) = 0 := by
  have h : ∀ᵐ z ∂volumeBase, ∀ i : Allowed N,
      curry x (MovingCellMate.input (0 : State a c first N)) (baseNeg z) i = 0 := by
    filter_upwards [MovingCellMate.curry_input x hN (0 : State a c first N),
      curry_zero (x := x) (a := a) (first := first) (N := N)] with z hz hzero i
    rw [hzero] at hz
    exact (hz i).trans (map_zero (RowMate.mateOp x.θ.boundary.symmetry))
  apply eq_zero_of_curry (x := x)
  filter_upwards [baseNeg_preserving.quasiMeasurePreserving.ae h] with z hz
  have hzz : baseNeg (baseNeg z) = z := by
    rcases z with ⟨d, P⟩
    simp only [baseNeg, neg_neg]
  simpa only [hzz] using hz

variable (I : QG.Canonical.BH.Inputs B)
    (common : ∀ R, (I.released.placement R).labelMeasure = (I.released.placement (r 0)).labelMeasure)
    {n : ℕ} (G : Ordered x.H (I.released.placement (r 0)).labelMeasure n)
    [hfinite : ∀ j, SFinite (I.released.placement (r j)).labelMeasure]
    (b : Radius) (rows : StoppedRows I)
    (hm : ∀ j hj hr side, CoefficientsMeasurable I rows j hj hr side)

local notation "labels[" j "]" => Placement.labelMeasure (I.released.placement (r j))
local notation "residual[" j "]" => Placement.residual (I.released.placement (r j))
local notation "axisRead[" cell ", " elig "]" =>
  OccupiedAnalysis.Axes.read (a := Cell.mk (Cell.dyad cell) (Cell.positive cell) false (Cell.index cell))
    (bandAxes I common G (r (Cell.dyad cell)) cell elig) (Cell.parity cell)
local notation "jointField[" j ", " hj ", " hr ", " s ", " v "]" =>
  signedTransform I j rows hj hr (hm j hj hr) s (blockRead B.clock j v)
local notation "analysisMap" => analysis B.clock (analyse I common G b rows hm)

private theorem analysis_active (a : Cell) (hj : B.clock.s.floor ≤ a.dyad) (hr : 0 < r a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (v : x.H.E) :
    analysisMap a v = coefficient I a.dyad axisRead[a, ha] b.b a (floor n)
      jointField[a.dyad, hj, hr, a.positive, v] :=
  OccupiedAnalysis.analyse_apply I common G b rows hm a hj hr ha (blockRead B.clock a.dyad v)

private theorem analysis_inactive (a : Cell)
    (ha : ¬ (B.clock.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty)) (v : x.H.E) :
    analysisMap a v = 0 := by
  simp only [analysis_apply, analyse, dite_eq_right ha, zero_apply]

set_option maxHeartbeats 2500000 in
/-- The joint field and band-axis actions give covariance on the ambient
analysis map, with the zero analysis on inactive cells. -/
theorem covariance
    (hrev : MeasurePreserving Front.reverse labels[0] labels[0])
    (pairSign : ∀ j, B.clock.s.floor ≤ j → ∀ u t,
      sign ((residual[j]).pair u t) = (residual[j]).pair (sign u) (sign t))
    (pairMate : ∀ j, B.clock.s.floor ≤ j → ∀ u t,
      physicalMate ((residual[j]).pair u t) = (residual[j]).pair (physicalMate u) (physicalMate t))
    (pairRotate : ∀ j, B.clock.s.floor ≤ j → ∀ (A : Lorentz), A.L (1, 0) = (1, 0) → ∀ u t,
      x.F.boost A ((residual[j]).pair u t) = (residual[j]).pair (x.F.boost A u) (x.F.boost A t))
    (axisSign : ∀ (a : Cell), B.clock.s.floor ≤ a.dyad →
      ∀ (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (i : Allowed (digits a.scaleIndex)),
        ∀ᵐ e ∂MeasureAxis I a.dyad,
          sign (axisRead[a, ha] (basis _ i) (Front.reverse e.1, e.2)) =
            (-1 : ℂ)^a.hardCount • axisRead[a, ha] (basis _ i) e)
    (axisMate : ∀ (a : Cell), B.clock.s.floor ≤ a.dyad →
      ∀ (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (i : Allowed (digits a.scaleIndex)),
        ∀ᵐ e ∂MeasureAxis I a.dyad,
          axisRead[a.mate, ha] (basis _ i) e = physicalMate (axisRead[a, ha] (basis _ i) e))
    (axisRotate : ∀ (a : Cell), B.clock.s.floor ≤ a.dyad →
      ∀ (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
        (i : Allowed (digits a.scaleIndex)), ∀ᵐ e ∂MeasureAxis I a.dyad,
          (x.F.boost A).symm (axisRead[a, ha] (basis _ i) e) =
            ∑ k : Fin (2 * i.val.2.2.1 + 1),
              signedSpinEntry a (restLift A hA) i.val.2.2.1 i.val.2.2.2 k •
                axisRead[a, ha] (basis _ (withMagnetic i k)) e)
    (fieldMomentum : ∀ j (hj : B.clock.s.floor ≤ j) (hr : 0 < r j) (side : Bool)
      (U : Set Space3), MeasurableSet U → ∀ v : x.H.E, ∀ᵐ p : JointIndex ∂JointMeasure I j,
        jointField[j, hj, hr, side, x.F.charge.P (Prod.snd ⁻¹' U) v] p =
          (residual[j]).right.pull
            (RowMomentum.cut x ((p.2.2.2 + ·) ⁻¹' momentumPreimage c U)) (jointField[j, hj, hr, side, v] p))
    (fieldSign : ∀ j (hj : B.clock.s.floor ≤ j) (hr : 0 < r j) (side : Bool) (v : x.H.E),
      ∀ᵐ p : JointIndex ∂JointMeasure I j,
        jointField[j, hj, hr, side, sign v] p = sign (jointField[j, hj, hr, side, v] (Front.reverse p.1, p.2)))
    (fieldRotate : ∀ j (hj : B.clock.s.floor ≤ j) (hr : 0 < r j) (side : Bool)
      (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : x.H.E), ∀ᵐ p : JointIndex ∂JointMeasure I j,
        jointField[j, hj, hr, side, x.F.boost A v] p =
          x.F.boost A (jointField[j, hj, hr, side, v]
            (p.1, p.2.1, p.2.2.1, (restLift A hA).momentum.symm p.2.2.2))) :
    AnalysisCovariance analysisMap where
  momentum U hU a v := by
    by_cases ha : B.clock.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · let hr := positive a.dyad
      have hActive := analysis_active I common G b rows hm a ha.1 hr ha.2
      rw [hActive, hActive]
      exact OccupiedMomentum.coefficient_momentum I a.dyad axisRead[a, ha.2] a rfl b.b
        (floor n) ha.2.1 ha.2.2 _ _ (momentumPreimage_measurable (c := c) hU)
        (fieldMomentum a.dyad ha.1 hr a.positive U hU v)
    · have hInactive := analysis_inactive I common G b rows hm a ha
      rw [hInactive, hInactive]
      exact (momentum_zero (x := x) (momentumPreimage_measurable (c := c) hU)).symm
  scalar a v := by
    by_cases ha : B.clock.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · let hr := positive a.dyad
      have hActive := analysis_active I common G b rows hm a ha.1 hr ha.2
      have hrev' : MeasurePreserving Front.reverse labels[a.dyad] labels[a.dyad] := by
        rw [common (r a.dyad)]
        exact hrev
      rw [hActive, hActive]
      exact OccupiedScalar.coefficient_sign I a.dyad hrev' (pairSign a.dyad ha.1) axisRead[a, ha.2]
        b.b a rfl (floor n) ha.2.1 ha.2.2 (axisSign a ha.1 ha.2) _ _
        (fieldSign a.dyad ha.1 hr a.positive v)
    · have hInactive := analysis_inactive I common G b rows hm a ha
      rw [hInactive, hInactive]
      exact (sign_zero (x := x)).symm
  mate a v := by
    by_cases ha : B.clock.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · let hr := positive a.dyad
      let u := blockRead B.clock a.dyad v
      let read := axisRead[a, ha.2]
      let readMate : OccupiedExtract.Read I a.dyad (digits a.scaleIndex) := axisRead[a.mate, ha.2]
      let opposite (t : (B.clock.H a.dyad).E) :=
        coefficient I a.dyad readMate b.b a.mate (floor n)
          (signedTransform I a.dyad rows ha.1 hr (hm a.dyad ha.1 hr) (!a.positive) t)
      have hLeft : analysisMap a.mate (physicalMate v) = opposite (blockRead B.clock a.dyad (physicalMate v)) :=
        analysis_active I common G b rows hm a.mate ha.1 hr ha.2 (physicalMate v)
      have hBlock := congrArg opposite (blockRead_mate B a.dyad ha.1 v)
      have hCoeff : opposite (blockMate B.clock a.dyad u) = MovingCellMate.input
          (coefficient I a.dyad read b.b a (floor n) jointField[a.dyad, ha.1, hr, a.positive, v]) :=
        OccupiedPackedMate.coefficient_mate I a.dyad read readMate
          (pairMate a.dyad ha.1) (axisMate a ha.1 ha.2) rows ha.1 hr (hm a.dyad ha.1 hr)
          a rfl b.b (floor n) ha.2.1 ha.2.2 (digits_pos _) u
      have hRight := congrArg MovingCellMate.input (analysis_active I common G b rows hm a ha.1 hr ha.2 v).symm
      exact hLeft.trans (hBlock.trans (hCoeff.trans hRight))
    · have hLeft : analysisMap a.mate (physicalMate v) = (0 : State a.mate c (floor n) (digits a.scaleIndex)) :=
        analysis_inactive I common G b rows hm a.mate ha (physicalMate v)
      have hRight : analysisMap a v = (0 : State a c (floor n) (digits a.scaleIndex)) :=
        analysis_inactive I common G b rows hm a ha v
      exact hLeft.trans ((mate_zero (x := x) (a := a) (first := floor n) (digits_pos a.scaleIndex)).symm.trans
        (congrArg MovingCellMate.input hRight.symm))
  rotation A hA a v := by
    by_cases ha : B.clock.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · let hr := positive a.dyad
      let U := x.F.boost A
      let g := jointField[a.dyad, ha.1, hr, a.positive, v]
      let g' := jointField[a.dyad, ha.1, hr, a.positive, U v]
      let packed := coefficient I a.dyad axisRead[a, ha.2] b.b a (floor n)
      let rotate := MovingAttachmentRotation.sectionRotate x a A hA (digits a.scaleIndex)
      have hT : MeasurePreserving id (MeasureAxis I a.dyad) (MeasureAxis I a.dyad) := MeasurePreserving.id _
      have hpair := pairRotate a.dyad ha.1 A hA
      have hsection := OccupiedSpinCut.sectionMap_rotate I a.dyad A hA U U hpair
        id hT (fun _ => rfl) (fun _ => rfl) a rfl b.b g g'
        (fieldRotate a.dyad ha.1 hr a.positive A hA v)
      have hLeft : curry x (analysisMap a (U v)) = curry x (packed g') :=
        congrArg (curry x) (analysis_active I common G b rows hm a ha.1 hr ha.2 (U v))
      have hCoeff : curry x (packed g') = rotate (curry x (packed g)) :=
        OccupiedSpinRead.curry_coefficient_rotate I a.dyad axisRead[a, ha.2] a A hA
          id hT U U hpair (axisRotate a ha.1 ha.2 A hA) b.b (floor n) ha.2.1 ha.2.2 g g' hsection
      have hRight := congrArg (fun t => rotate (curry x t)) (analysis_active I common G b rows hm a ha.1 hr ha.2 v).symm
      exact hLeft.trans (hCoeff.trans hRight)
    · have hInactive := analysis_inactive I common G b rows hm a ha
      rw [hInactive, hInactive]
      change curry x (0 : State a c (floor n) (digits a.scaleIndex)) =
        MovingAttachmentRotation.sectionRotate x a A hA (digits a.scaleIndex)
          (curry x (0 : State a c (floor n) (digits a.scaleIndex)))
      simp only [map_zero]

end QG.Scalar.Binding.OccupiedCovariance
