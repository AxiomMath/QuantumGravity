import QG.Scalar.Integration.LocalTests.RegisteredBandLift
import QG.Scalar.Integration.LocalTests.RegisteredVisibleSupport

/-! Exact spectator action of the position compression on every
joined input, with no count restriction. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Witness Boson Fields Recognition Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private outsideHilbert housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private vacuum_left vac_region from QG.Scalar.Integration.LocalTests.RegisteredBandLift

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {V : Set Space3}

/-- The lifted operator acts on the incident band, even if the other
factor has arbitrarily many particles. -/
theorem bandLift_join (hV : MeasurableSet V) (K : Op (bandSpace c V))
    {v w : (base c).H.E} (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w) :
    ∃ hz : InRegion (base c) V (bandLift c hV K w),
      bandLift c hV K (join hV hv hw) = join hV hv hz := by
  let z : (outsideHilbert (housingSectors (base c)) Vᶜ).E := K (right hV hw)
  have hz : InRegion (base c) V (z : (base c).H.E) :=
    InRegion.mono (base c) (inRegion_of_offBand (c := c) hV.compl z.property) (by simp)
  have hpair {a : (base c).H.E} (ha : InRegion (base c) Vᶜ a) :
      bandLift c hV K (join hV ha hw) = join hV ha hz :=
    (split (x := base c) hV).second K (left hV ha) (right hV hw)
  have he : bandLift c hV K w = (z : (base c).H.E) := by
    simpa only [vacuum_left hV hw, vacuum_left hV hz] using hpair (vac_region c Vᶜ)
  rw [he]
  exact ⟨hz, hpair hv⟩

/-- A test on the single band returns a vector supported in that band. -/
theorem bandLift_mem (hV : MeasurableSet V) (K : Op (bandSpace c V))
    {w : (base c).H.E} (hw : InRegion (base c) V w) :
    InRegion (base c) V (bandLift c hV K w) :=
  (bandLift_join hV K (vac_region c Vᶜ) hw).choose

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
