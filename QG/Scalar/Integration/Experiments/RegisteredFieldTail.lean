import QG.Scalar.Integration.Experiments.RegisteredFieldEscape
import QG.Scalar.Integration.Splitting.RegisteredSplitPrincipal
import QG.Scalar.Scattering.PairComparison.PairFamily

/-! The common outer action for the measured and comparison packets.
The clock and energy fit are fixed before the auxiliary experiment. -/

noncomputable section

namespace QG.Scalar.Integration.Marked.Opening

open Scattering.RadialRegistration (base FieldTail)
open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Scattering Fields
open RegisteredClockBlocks (ofClock)
open RegisteredEmission (PolygonCopies)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
    (L : Opening O) (H : L.Bounds) (P : PrincipalFactors c)
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)

local notation "F" => L.family H P
local notation "X" => finalCut F p o
local notation "f" => registeredFactors F p o

set_option backward.isDefEq.respectTransparency false in
/-- Both experiments use the occupied column of the original
localized table and the very same placement and mixed shift. -/
theorem fieldTail
    {J : ℝ} (d : Canonical.BH.HighClock X f J) (E : FieldPrincipalEnclosure d)
    (head : O.Q = (ofClock F p o d).Q P.placement.map)
    {C₀ : ℝ} (copies : PolygonCopies L.generators C₀ N)
    (one : Function.Injective copies.s)
    (grid : ∀ q, let u := copies.s q
      u.2.2 ≤ 1/16 ∧ (∃ n : ℤ, u.2.1 = n * weight d.s u.1) ∧ ∃ m : ℕ, u.2.2 = m * d.s.ζ u.1)
    (frames : ∀ q, uniformFrames (copies.μ q))
    (poles : ∀ q, (copies.chart q).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole)
    (Q : FactorMap (elementaryBoundary c))
    (low : ∀ v, Q.map (particleCut completedSectors 4 v) = particleCut completedSectors 4 v)
    (free : Canonical.CellFrame.decaysOnFree (base c)
      (unitaryOp (H := (base c).H) Q.map - 1))
    (split : ∀ out, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (unitaryOp (H := (base c).H) Q.map)) :
    FieldTail Q P.placement (QG.Scalar.Binding.PrivateBinding.bind T) (L.rotation H P) O.occupied (L.emission H) :=
  ⟨L.cover H P, E.low, RegisteredSplitting.outer_fixes_one Q low,
    L.fieldEscape H P p o d E head copies one grid frames poles, free, split⟩

end QG.Scalar.Integration.Marked.Opening
