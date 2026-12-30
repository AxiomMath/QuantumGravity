import QG.Scalar.Integration.Placement.RegisteredOpeningColumns
import QG.Scalar.Integration.Placement.RegisteredPhysicalEmission
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedEmissionCopies

/-! Identification of the physical depth projectors used for the
initial sine prices on the two bank presentations. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Witness QG.Approximation
open QG.Canonical.BH.IdleLaw (Feed Live)

namespace QG.Scalar.Fields

open QG.Scalar.Microscopic QG.Scalar.Integration
open RadialEmissionBank (PhysicalSources physicalLevels physicalEmbed embedSource)
open private range_projection_eq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

private theorem reserve_source_ext {c : Constants} {x : Realized c} {r : ℝ}
    {S T : QG.Scalar.Binding.BindingPhysicalSource.SourceAtRadius (x := x) r} (h : S.space = T.space) :
    S = T := by
  cases S
  cases T
  cases h
  rfl

private theorem physical_reserve_levels_congr {c : Constants} {x : Realized c}
    (S T : PhysicalSources x)
    (h : ∀ j, (S.source (false, j)).space = (T.source (false, j)).space) (d j : ℕ) :
    (physicalLevels S false).level d j = (physicalLevels T false).level d j := by
  have hs : S.source (false, j) = T.source (false, j) := reserve_source_ext (h j)
  change (QG.Scalar.Binding.BindingCopyShift.rangeProjection (physicalEmbed S false) d j) =
    QG.Scalar.Binding.BindingCopyShift.rangeProjection (physicalEmbed T false) d j
  apply range_projection_eq
  · exact ⟨((physicalLevels S false).projection d j).2, ((physicalLevels S false).projection d j).1⟩
  · exact ⟨((physicalLevels T false).projection d j).2, ((physicalLevels T false).projection d j).1⟩
  · change ((QG.Scalar.Binding.BindingCopyShift.rangeProjection (physicalEmbed S false) d j).range : Set x.H.E) =
      ((QG.Scalar.Binding.BindingCopyShift.rangeProjection (physicalEmbed T false) d j).range : Set x.H.E)
    rw [QG.Scalar.Binding.BindingCopyShift.rangeProjection_range, QG.Scalar.Binding.BindingCopyShift.rangeProjection_range]
    change Set.range (physicalEmbed S false d j) = Set.range (physicalEmbed T false d j)
    exact congrArg (fun s => Set.range (embedSource x (false, j) d s)) hs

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

/-- All depth projectors in the registered and selected banks coincide if
the admitted generators are identified and the 8r source uses the same
late projection. This equality concerns the projectors used for initial
prices, and does not require identification of the depth successors. -/
theorem response_registered_bank_levels
    (hGen : L.generators.generators = PhysicalAdmittedDepths.generators copies)
    (hReserve : ∀ j, (src.source (false, j)).space = (O.Q j).range) :
    ∀ d j side, (E).source.level d (j, side) = (Esel).source.level d (j, side) := by
  intro d j side
  cases side
  · rw [(E).defectLevel, (Esel).defectLevel]
    apply physical_reserve_levels_congr
    intro k
    change (L.sources.source (false, k)).space = (src.source (false, k)).space
    exact (L.ranges k).trans (hReserve k).symm
  · let P := (E).source.level d (j, true)
    let Q := PhysicalAdmittedDepths.level copies d j
    change P = Q
    have hP := (E).source.projection d (j, true)
    have hQ := PhysicalAdmittedDepths.level_project copies d j
    apply range_projection_eq (x := X) ⟨hP.2, hP.1⟩ ⟨hQ.2, hQ.1⟩
    ext v
    change v ∈ Set.range P ↔ v ∈ Set.range Q
    have hRange {T : Op (X).H} (hT : IsIdempotentElem T) :
        v ∈ Set.range T ↔ T v = v := by
      constructor
      · rintro ⟨u, rfl⟩
        exact DFunLike.congr_fun hT.eq u
      · intro hv
        exact ⟨v, hv⟩
    rw [hRange hP.2, hRange hQ.2, PhysicalAdmittedDepths.level_fixed_iff]
    have hEq : L.generators.generators d j = PhysicalAdmittedDepths.generators copies d j :=
      congrFun (congrFun hGen d) j
    exact (L.generators.enclosure d j (show completedHilbert.E from v)).trans
      (by rw [hEq]; rfl)

end QG.Scalar.Fields
