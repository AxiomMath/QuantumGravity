import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedMarks
import QG.Scalar.Dynamics.Einstein.Opening.RelativeRegular
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseLow
import QG.Scalar.Dynamics.Einstein.MarkedWords.TailPairs

/-! The three tests on one restricted slab. The radial clock is the one
installed on the original cut. Restriction changes the classical radius
and preserves all the physical words and graph norms. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Witness Boson Fields QG.Approximation

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "E" => D.background F p o
local notation "f" => D.factors F p o

set_option backward.isDefEq.respectTransparency false in
/-- The three physical comparisons on the same slab. The ordered
pairs use the physical field on the dense union of finite bands. -/
theorem einsteinLimit_of_core (orders : QG.Scalar.Integration.RegisteredCutOrders X₀)
    (hLow : NewtonLowSquare f completedSectors (Barriers.threshold c (D.e.bound * D.e.small)))
    (hTiny : TinyRange W D.s) {win : Canonical.RadialDelay.Windows}
    (hRadial : SoftParticlePrice f completedSectors win.stage)
    (hMarks : ∀ U, Canonical.GoodFamily E U → FittedMarks W E D.S f completedSectors U)
    (hOpening : OpeningFit W E f completedSectors win)
    (hJ : ComovingPrice X₀ (X₀).J.symm) (hWaits : ComovingWaits X₀)
    (hCentres : ∀ s, FixedList s → ResponseFit W E s)
    (hPairs : ∀ s, FixedList s → ResponseCorePairs W s) :
    Canonical.EinsteinLimit W E D.S := by
  have hTraj := trajectories_of_fitted_marks D F p o orders hLow hMarks
  have hEnergy := relativeEnergy_of_fit D F p o orders hLow (fun U hU => (hTraj.2 U hU).1)
    hTiny hRadial hOpening
  have hAssigned : Assigned X₀ f :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) o p.registeredApproximation
  apply D.dynamics F p o hTraj hEnergy
  exact response_of_core_pairs W E (lateShear c) completedSectors whiteBasis rfl rfl
    hAssigned hBounds hPairs fun s hs =>
      response_low_of_centres W E (lateShear c) completedSectors whiteBasis
        rfl rfl hJ hWaits s (hCentres s hs)

set_option backward.isDefEq.respectTransparency false in
/-- The signed segment fits imply both the good-family conclusion and
the compact part of relative energy. The two remaining ray fits and the
high spectral return are tested on the very same field. -/
theorem einsteinLimit_of_fits (orders : QG.Scalar.Integration.RegisteredCutOrders X₀)
    (hLow : NewtonLowSquare f completedSectors (Barriers.threshold c (D.e.bound * D.e.small)))
    (hTiny : TinyRange W D.s) {win : Canonical.RadialDelay.Windows}
    (hRadial : SoftParticlePrice f completedSectors win.stage)
    (hMarks : ∀ U, Canonical.GoodFamily E U → FittedMarks W E D.S f completedSectors U)
    (hOpening : OpeningFit W E f completedSectors win)
    (hJ : ComovingPrice X₀ (X₀).J.symm) (hWaits : ComovingWaits X₀)
    (hCentres : ∀ s, FixedList s → ResponseFit W E s)
    {pack : Packets X₀} {A : CollisionData}
    (R : Canonical.RadialProduct.Data pack A f)
    (hEnd : R.EndGraphBounds false)
    (hUpper : ∀ s, FixedList s → ∀ δ > (0 : ℝ),
      ResponseUpperReturns W completedSectors s R δ) :
    Canonical.EinsteinLimit W E D.S := by
  have hAssigned : Assigned X₀ f :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) o p.registeredApproximation
  refine einsteinLimit_of_core D F p o orders hLow hTiny hRadial hMarks hOpening hJ hWaits
    hCentres ?_
  intro s hs
  refine response_core_pairs_of_tail W (lateShear c) completedSectors whiteBasis rfl rfl
    hAssigned hBounds s hs fun δ hδ => ?_
  refine response_tail_pairs_of_returns W (lateShear c) completedSectors whiteBasis rfl rfl
    hAssigned hBounds s hs ?_
  exact response_mixed_of_upper W completedSectors s hAssigned rfl R hEnd (hUpper s hs δ hδ)

end QG.Scalar.Dynamics.Einstein
