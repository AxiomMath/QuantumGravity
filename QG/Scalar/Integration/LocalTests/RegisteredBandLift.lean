import QG.Scalar.Integration.LocalTests.RegisteredVisibleJoin
import QG.Scalar.Integration.LocalTests.RegisteredVisibleSlices
import QG.Witness.Dilation

/-! Lift a single band operator to the completed field. In particular the position tests of
`sp:I:qu:outer` use the identity on every spectator outside their own frequency band. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Witness Boson Recognition Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private outsideHilbert housingSectors maskedCoherent from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private split left right onCoherent masked_left masked_right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private expVec_inRegion from QG.Scalar.Integration.LocalTests.RegisteredVisibleJoin

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The actual closed subspace of states supported in the band. -/
def bandSpace (c : Constants) (V : Set Space3) : Hilbert :=
  outsideHilbert (housingSectors (base c)) Vᶜ

/-- Tensor the physical compression with the identity on all other modes. -/
def bandLift (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (K : Op (bandSpace c V)) : Op completedHilbert :=
  (split (x := base c) hV).right.pull K

variable {c : Constants} {V : Set Space3}

theorem bandLift_smul (hV : MeasurableSet V) (a : ℂ) (K : Op (bandSpace c V)) :
    bandLift c hV (a • K) = a • bandLift c hV K :=
  map_smul (split (x := base c) hV).right.pull a K

theorem bandLift_adjoint (hV : MeasurableSet V) (K : Op (bandSpace c V)) :
    (bandLift c hV K).adjoint = bandLift c hV K.adjoint :=
  (pullAdjoint (split (x := base c) hV).right.toOperation K).symm

theorem bandLift_norm_le (hV : MeasurableSet V) (K : Op (bandSpace c V)) :
    ‖bandLift c hV K‖ ≤ ‖K‖ :=
  pullNorm (split (x := base c) hV).right.toOperation K

theorem bandLift_selfAdjoint (hV : MeasurableSet V) {K : Op (bandSpace c V)}
    (hK : IsSelfAdjoint K) : IsSelfAdjoint (bandLift c hV K) := by
  change (bandLift c hV K).adjoint = _
  rw [bandLift_adjoint, hK.adjoint_eq]

private theorem split_exp (c : Constants) (hV : MeasurableSet V) {f : Amp} (hf : Amplitude f) :
    ∃ (ho : InRegion (base c) Vᶜ ((base c).F.expVec (Vᶜ.indicator f)))
      (hi : InRegion (base c) V ((base c).F.expVec (V.indicator f))),
      (base c).F.expVec f = join hV ho hi := by
  let g : ValidAmp := ⟨f,hf⟩
  have hin : Amplitude (V.indicator f) := by
    simpa only [compl_compl] using amplitude_offBand hV.compl hf
  have ho : InRegion (base c) Vᶜ ((base c).F.expVec (Vᶜ.indicator f)) :=
    expVec_inRegion (amplitude_offBand hV hf) (fun _ hp => indicator_of_notMem hp f)
  have hi : InRegion (base c) V ((base c).F.expVec (V.indicator f)) :=
    expVec_inRegion hin (fun _ hp => indicator_of_notMem hp f)
  have hl : left hV ho = maskedCoherent (housingSectors (base c)) V g :=
    Subtype.ext (masked_left (x := base c) hV g).symm
  have hr : right hV hi = maskedCoherent (housingSectors (base c)) Vᶜ g :=
    Subtype.ext (masked_right (x := base c) hV g).symm
  refine ⟨ho,hi,?_⟩
  rw [QG.Scalar.Microscopic.BandFockProduct.join,hl,hr,onCoherent]
  congr 1
  funext p
  by_cases hp : p ∈ V <;> simp [g,hp]

private theorem vac_region (c : Constants) (U : Set Space3) :
    InRegion (base c) U ((base c).F.expVec 0) :=
  expVec_inRegion zero_amplitude (fun _ _ => rfl)

private theorem vac_scalar {f : Amp} (hf : Amplitude f) :
    ⟪completedSectors.expVec f, completedSectors.expVec 0⟫_ℂ = 1 := by
  rw [completedSectors.coherent_pair hf zero_amplitude]
  simp [pairAmp]

private theorem vacuum_left (hV : MeasurableSet V) {v : (base c).H.E}
    (hv : InRegion (base c) V v) :
    join hV (vac_region c Vᶜ) hv = v := by
  apply eq_of_coherent
  intro f hf
  rw [join_coherent hV _ _ hf]
  change ⟪completedSectors.expVec f, completedSectors.expVec 0⟫_ℂ * _ = _
  rw [vac_scalar hf, one_mul]

private theorem vacuum_right (hV : MeasurableSet V) {v : (base c).H.E}
    (hv : InRegion (base c) Vᶜ v) :
    join hV hv (vac_region c V) = v := by
  apply eq_of_coherent
  intro f hf
  rw [join_coherent hV _ _ hf]
  change _ * ⟪completedSectors.expVec f, completedSectors.expVec 0⟫_ℂ = _
  rw [vac_scalar hf, mul_one]

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
