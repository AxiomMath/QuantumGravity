import QG.Scalar.Measurements.Laboratory.InstalledRows
import QG.Scalar.Laboratory.Communication.Probes.ShearComplete

/-! The stress rows and the two conclusions for the installed experiment.
The common law supplies the signed orders on the cut. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Witness Boson

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- For each smoothing choose a single row bound before choosing a
history, its proper averages or the ensemble to be measured. -/
theorem split_supply (ha : Assigned x f) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (R : Smoothing) :
    ∃ B ≥ (0 : ℝ), SplitSupply x R B :=
  splitSupply_of_wickPrice ha A S b hx (dense_fifth_of_registeredCutOrders orders S hF)
    (fun R' => (normal_prices A S R').wick b) R

/-- Theorem 6 for a signed cut with the announced lists installed.
The marked construction derives the orders and installs the lists. -/
theorem laboratory_of_placement (w : Field x) (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S b) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (ha : Assigned x f)
    (placement : (announceStages w A S b hx hF orders ha).Placement) :
    Canonical.Laboratory w :=
  laboratory_of_normalPrices w A S b hx hF orders ha placement (normal_prices A S)

/-- On the installation the same patterns, shots, delivery, bounds and resolved comparisons
also serve after the two native access tests. -/
theorem ElementaryPlan.Installed.conclusions
    {P Q : ℕ → JointPrice} {Y : ElementaryPlan c P Q} {r : Registration c}
    (h : Y.Installed r) :
    Canonical.Laboratory r.field ∧ ∀ rule, h.placement.experiment.access rule →
      Canonical.NativeLab.Laboratory r.field rule :=
  h.laboratory_of_normalPrices (normal_prices (lateShear c) completedSectors)

end QG.Scalar.Measurements.Laboratory
