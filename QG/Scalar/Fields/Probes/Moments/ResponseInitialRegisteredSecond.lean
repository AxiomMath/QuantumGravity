import QG.Scalar.Fields.Probes.Moments.ResponseInitialRegisteredBank

/-! The registered second clock column in the selected sine bank. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Witness QG.Approximation
open QG.Canonical.BH.IdleLaw (Feed Live)

namespace QG.Scalar.Fields

open QG.Scalar.Microscopic QG.Scalar.Integration
open RadialEmissionBank (PhysicalSources physicalLevels physicalEmbed embedSource)

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C τ : ℝ}
  {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ}
  {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
  {axes : WeightedAxes} {a : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
  (p : CutPlan F.finalLaws axes a) (o : OperatingData completedHilbert)

local notation "X" => finalCut F p o
local notation "E" => registeredPhysicalEmission L.bank F p o

variable {f : Factors (finalCut F p o)} {w : Field (finalCut F p o)}
  {J : ℝ} {barrier : Barrier}
  {Y : QG.Canonical.BH.System w f J barrier}
  (A : PhysicalStationaryOpening.Family Y)
  (G : ∀ s : Live Y, Feed QG.Scalar.Binding.radiusCalibration (A.table.atKey s))
  (windows : ∀ s : Live Y, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
  (src : PhysicalSources (finalCut F p o))
  (actions : (PhysicalSelectedEmissionCopies.source A G windows src).PhysicalIntertwining)

local notation "copies" => PhysicalPolygonCopyShift.copies A G windows
local notation "Esel" => PhysicalSelectedEmissionCopies.factorInputs A G windows src actions

/-- The selected depth-zero bank exhausts the actual second clock column. -/
theorem response_registered_second_dyad (P : PrincipalFactors c)
    (hGen : L.generators.generators = PhysicalAdmittedDepths.generators copies)
    (hReserve : ∀ j, (src.source (false, j)).space = (O.Q j).range)
    (j : ℕ) (u : completedHilbert.E) :
    let z : completedHilbert.E := ((L.clock P).defect j).second u
    (Esel).source.level 0 (j, true) z + (Esel).source.level 0 (j, false) z = z := by
  intro z
  have hLevel := response_registered_bank_levels L F p o A G windows src actions hGen hReserve
  rw [← hLevel 0 j true, ← hLevel 0 j false]
  exact PhysicalSecondColumns.second_fixed L.read O.project L.ranges j u

end QG.Scalar.Fields
