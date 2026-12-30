import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneBlock
import QG.Scalar.Geometry.Dirichlet.FieldResidual

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

theorem flight_frame_block_coefficient (c : Constants) (i j : AuxiliarySlot) (k l : Axis) :
    let F := fun H => flightFramePlaneBlock c H i j k l
    ContinuousAt (fun z => F (DensityValues.ofCoords z)) flatValues.coords ∧
      Coefficient (fun z x => F (fieldValues c z x)) := by
  intro F
  let D := flightFramePlaneAux (Pi.single k 1) (Pi.single j 1)
  let E := flightFramePlaneAux (Pi.single l 1) (Pi.single i 1)
  have hH : DensityValuesSmoothAt DensityValues.ofCoords 0 flatValues.coords := by
    constructor
    · intro a b
      have h : Continuous (fun z : ValueCoordinates => z.1 a b) :=
        (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
      exact (contDiff_zero.mpr h).contDiffAt
    · exact (contDiff_zero.mpr continuous_snd.fst).contDiffAt
    · intro a
      exact (contDiff_zero.mpr ((continuous_apply a).comp continuous_snd.snd)).contDiffAt
  have hRates (R : DensityRates) :
      DensityRatesSmoothAt (fun _ : ValueCoordinates => R) 0 flatValues.coords := by
    constructor <;> intros <;> exact contDiffAt_const
  have hDet : 0 < (DensityValues.ofCoords flatValues.coords).metric.det := by
    change 0 < (1 : Mat3).det
    simp
  refine ⟨?_, ?_⟩
  · exact ((densityRatePair_smooth c hH (hRates D) (hRates E) hDet).add
      (densityRatePair_smooth c hH (hRates E) (hRates D) hDet)).continuousAt
  · exact ((fieldValueFamily c).pair (fieldValues_origin_det c) c D E).add
      ((fieldValueFamily c).pair (fieldValues_origin_det c) c E D)

end QG.Scalar.Fields
