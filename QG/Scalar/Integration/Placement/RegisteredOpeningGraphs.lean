import QG.Scalar.Integration.Emission.RegisteredAdmittedBand
import QG.Scalar.Integration.Emission.RegisteredEmissionGraph

/-! Recover the graph fields of the opening from the actual polygon
generators, independently of the plan or of a fitted clock. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredOpeningColumns

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open Canonical.EmissionCovariance (Data)
open Canonical.BH.IdleLaw (Live Feed)
open RegisteredEmission (AllDepths PhysicalTuples)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C τ K : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- The physical level estimates give both head graphs and the two
source shifts. Covariance remains on the actual three columns. -/
theorem bounds (hK : 17 ≤ K) (h : AllDepths C K N)
    (tuples : PhysicalTuples X C N L.generators.generators)
    (admitted : ∀ j, Data (x := X) (L.read.column j))
    (cosine : ∀ j, Data (x := X)
      ((L.resolution j).bounded (fun t => (Real.cos (L.angle t) : ℂ)) * O.Q j))
    (sine : ∀ j, Data (x := X)
      ((L.resolution j).bounded (fun t => (Real.sin (L.angle t) : ℂ)) * O.Q j)) :
    L.Bounds := by
  obtain ⟨hV, hA, hS⟩ := registeredEmissionGraphs L.bank L.onDyad hK (h L.generators tuples)
  exact ⟨admitted, cosine, sine, hV, hA, hS⟩

/-- An opening on any registration of the original Fock carrier gives
the required elementary tuples. Only equality of the generators enters. -/
theorem tuples {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    {w : Field (finalCut F p o)} {f : Factors (finalCut F p o)} {J : ℝ} {barrier : Barrier}
    {Y : Canonical.BH.System w f J barrier} (W : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family Y)
    {feed : ∀ s : Live Y, Feed QG.Scalar.Binding.radiusCalibration (W.table.atKey s)}
    {IZ : Iso (finalCut F p o).H (finalCut F p o).H}
    (copies : ∀ s : Live Y, Canonical.EmissionSpace.Copies QG.Scalar.Binding.radiusCalibration (W.table.atKey s).initial
      (feed s).bodies.τ (feed s).bodies.C (W.table.atKey s).d (W.table.atKey s).polygonShapes IZ)
    (hfloor : N ≤ Y.clock.s.floor) (hC : ∀ s, (feed s).bodies.C ≤ max C (r s.val.1 ^ (1/10:ℝ)))
    (hgen : L.generators.generators =
      QG.Scalar.Microscopic.PhysicalAdmittedDepths.generators (T := W.table) (feed := feed) copies) :
    PhysicalTuples X C N L.generators.generators := by
  rw [hgen]
  exact RegisteredEmission.tuples_of_copies W (feed := feed) copies hfloor hC

end QG.Scalar.Integration.RegisteredOpeningColumns
