import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedFlights
import QG.Scalar.Fields.Operators.MarkedGaussian
import QG.Scalar.Integration.Experiments.RegisteredCommonChart

/-! The two source measurements and the causal experiment on one
registered cut, prior to the energy and response tests. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Witness Boson Fields QG.Approximation

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "W" => D.field F p o
local notation "E" => D.background F p o

/-- Reuse the orders of the unreduced cut. The weighted chart restriction
preserves both energy graphs and the joint orders. -/
theorem fieldRmsAt (orders : QG.Scalar.Integration.RegisteredCutOrders (QG.Scalar.Integration.finalCut F p o))
    {U : Set History} (hU : Canonical.GoodFamily E U) (fit : FittedFlights W E U)
    {f : Amp} (hf : Probe c f) :
    ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ U, MarkedFieldRms W E L ε d f :=
  fit.rms W E (lateShear c) completedSectors whiteBasis rfl rfl
    ⟨orders.forward, orders.inverse, orders.joint⟩ F.finalLaws.field.1 hU hf

/-- A single signed flight construction supplies the Fourier readings and
the differentiated stress experiment for every permitted basis. -/
theorem readingsAt (orders : QG.Scalar.Integration.RegisteredCutOrders (QG.Scalar.Integration.finalCut F p o))
    (fit : ∀ U, Canonical.GoodFamily E U → FittedFlights W E U) :
    ∀ b, Canonical.Reconstruction W E b ∧ Canonical.StressTest W E b :=
  D.readings F p o fun U hU _ hf => fieldRmsAt D F p o orders hU (fit U hU) hf

/-- Only the pointwise coherent-column comparison is needed for the
causal experiment. The transformation of the inserted label uses the
inverse of the selected tangent for the full incident history. -/
theorem causalAt
    (letter : ∀ d, Canonical.Regular E d → ∀ h, Mark d h → ∀ f, Probe c f →
      ∀ g, Amplitude g →
        let x := D.final F p o
        Tendsto (fun L : ℝ =>
          ‖fluctuation W L (h,f) (x.F.scaling L (completedSectors.displacement g x.o)) -
            x.F.scaling L (completedSectors.displacement ((D.S h).inverse f)
              (completedSectors.displacement g x.o))‖) atTop (𝓝 0)) :
    Canonical.CausalPhase W E :=
  D.causal W E rfl rfl le_rfl le_rfl le_rfl D.linearizes
    (markedCharacteristics_of_coherent W E D.S completedSectors rfl letter) D.finite

end QG.Scalar.Dynamics.Einstein
