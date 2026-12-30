import QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleSpectators
import QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationSlots

/-! The ordered triple coefficient chart inside a full physical occupation. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel

/-- The marked triple occupies the first three slots and its shape lies in the indicated cut. -/
def orderedTripleOccupationCut (b : Bool) (n : ℕ) : Set (Shell (2+(1+n))) :=
  (occupationSlotEquiv 1 n Space3).symm ⁻¹' orderedTripleSplitCut b n

theorem measurableSet_orderedTripleOccupationCut (b : Bool) (n : ℕ) :
    MeasurableSet (orderedTripleOccupationCut b n) :=
  (measurableSet_orderedTripleSplitCut b n).preimage (occupationSlotEquiv 1 n Space3).symm.measurable

/-- Reconstruct the complete labelled occupation with the marked triple first. -/
def orderedTripleOccupationMap (b : Bool) (n : ℕ) (P : Four)
    (z : Shell n × OrderedTripleCoordinates b) : Shell (2+(1+n)) :=
  occupationSlotEquiv 1 n Space3 (orderedTripleSpectatorMap b n P z)

theorem orderedTripleOccupationMap_measurePreserving (b : Bool) (n : ℕ) (P : Four) :
    MeasurePreserving (orderedTripleOccupationMap b n P) (orderedTripleSpectatorMeasure b n P)
      ((occupationFibreMeasure (1+n) P).restrict (orderedTripleOccupationCut b n)) := by
  let e := occupationSlotEquiv 1 n Space3
  have hpre : e ⁻¹' orderedTripleOccupationCut b n = orderedTripleSplitCut b n := by
    ext z
    change e.symm (e z) ∈ orderedTripleSplitCut b n ↔ z ∈ orderedTripleSplitCut b n
    rw [e.symm_apply_apply]
  have he := (occupationSlotEquiv_measurePreserving 1 n P).restrict_preimage
    (measurableSet_orderedTripleOccupationCut b n)
  change MeasurePreserving e ((occupationSplitMeasure 1 n P).restrict
    (e ⁻¹' orderedTripleOccupationCut b n)) _ at he
  rw [hpre] at he
  exact he.comp (orderedTripleSpectatorMap_measurePreserving b n P)

local instance : MeasurableSpace Component := ⊤
local instance : MeasurableSingletonClass Component := ⟨fun _ => trivial⟩

/-- The momentum chart and the active-first spin labels preserve their product
measure, with counting measure on each spin tuple. -/
theorem orderedTripleOccupationSpinMap_measurePreserving (b : Bool) (n : ℕ) (P : Four) :
    MeasurePreserving (Prod.map (orderedTripleOccupationMap b n P) (occupationSlotEquiv 1 n Component))
      ((orderedTripleSpectatorMeasure b n P).prod
        ((Measure.count : Measure (Spins n)).prod (Measure.count : Measure (Spins 3))))
      (((occupationFibreMeasure (1+n) P).restrict (orderedTripleOccupationCut b n)).prod
        (Measure.count : Measure (Spins (2+(1+n))))) :=
  (orderedTripleOccupationMap_measurePreserving b n P).prod (occupationSpinSlots_measurePreserving 1 n)

end QG.Scalar.Scattering.AnnularFrame
