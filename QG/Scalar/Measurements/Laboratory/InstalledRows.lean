import QG.Scalar.Laboratory.Communication.Probes.MomentumEntries
import QG.Scalar.Measurements.Laboratory.InstalledNormal

/-! The measured rows on the final cut. Both comparisons use a common
bound chosen before the restart rate, on the installed shots. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {P Q : ℕ → JointPrice} {Y : ElementaryPlan c P Q}
    {r : Registration c}

namespace ElementaryPlan.Installed

variable (h : Y.Installed r)

include h in
theorem split (price : ShearPrices (lateShear c) completedSectors) :
    ∃ B ≥ (0 : ℝ), SplitSupply r.x smoothing B :=
  splitSupply_of_wickPrice r.assigned (lateShear c) completedSectors whiteBasis rfl
    (dense_fifth_of_registeredCutOrders h.orders completedSectors rfl)
    (fun R => (normalPrices_of_flights price.flights R).wick whiteBasis) smoothing

/-- Both faces, on the same calendar and with the preannounced budget.
The bound works simultaneously for the ordinary and calibration shots. -/
theorem comparisons (price : ShearPrices (lateShear c) completedSectors)
    (outer : ℝ) (ho : 0 < outer) (A : ℝ) (hA : 0 < A) :
    let E := h.placement.experiment
    ∃ C > A, ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop, η j ≤ ε j ∧
          Canonical.Lab.comparison (E.T j) smoothing j (Y.calendar.raw.links j)
            A outer C (η j) (ε j) ∧
          Canonical.Timing.trialGeometry r.x (E.shots j) smoothing j (Y.calendar.raw.links j)
            A outer C (η j) (ε j) := by
  obtain ⟨B,hB,rows⟩ := h.split price
  exact h.placement.experiment.comparisons_of_delivery completedSectors rfl h.orders
    hB rows h.delivery outer ho A hA

end ElementaryPlan.Installed

end QG.Scalar.Measurements.Laboratory
