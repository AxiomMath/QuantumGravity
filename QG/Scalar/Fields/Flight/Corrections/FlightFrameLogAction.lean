import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSlope
import QG.Scalar.Fields.Flight.Corrections.FlightFrameEntryAction
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientMoments
import QG.Scalar.Fields.Flight.Columns.FlightFrameSlotProjection

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

theorem flight_frame_log_action {U : Out} {V : In} {J : Mate}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hJ : ∀ u : FourierLp, ⇑(J u) =ᵐ[volume] fun k => conj (u (-k)))
    (hI : IsOpen I) {f : E → Function3} (hf : FlightFrameCoefficient I f)
    {t : E} (ht : t ∈ I) {Y : FrameOp} (hY : FlightFrameLogKernel (f t) Y) (u : amplitudeSpace) :
    Y u = V (fun i => flightFramePositionOp (fun x => ((flightFrameScale i * f t x : ℝ) : ℂ))
      (J (U u i))) := by
  classical
  let K : Set E := {t}
  have htK : t ∈ K := mem_singleton t
  have hK : IsCompact K := isCompact_singleton
  have hKI : K ⊆ I := singleton_subset_iff.mpr ht
  let F (i : Component) : E → Function3 := flightFrameScale i • f
  have hF (i : Component) : FlightFrameCoefficient I (F i) := hf.scale (flightFrameScale i)
  have hSpec (i : Component) : ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      ∀ x, radialAngularInverse d x = ((flightFrameScale i * f t x : ℝ) : ℂ) := by
    obtain ⟨_, _, hMom⟩ := (hF i).moments hI hK hKI 0
    obtain ⟨d, hd, hi, he, _⟩ := hMom t htK
    exact ⟨d, hd, hi, he⟩
  choose d hd hi he using hSpec
  let w (i : Component) := flightFramePositionOp (fun x => (F i t x : ℂ)) (J (U u i))
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  have hCols (i : Component) : ⇑(w i) =ᵐ[volume]
      radialAngularProductSpectrum (d i) (fun k => conj (frameRep u.val (-k) i)) := by
    have hInput : ⇑(J (U u i)) =ᵐ[volume] fun k => conj (frameRep u.val (-k) i) :=
      (hJ (U u i)).trans ((hNeg.ae (hU u i)).mono fun _ hk => congrArg conj hk)
    obtain ⟨_, _, hMultiplier⟩ := (FlightFrameAtInfinity.vanishing (hF i)).multiplier hI hK hKI
    obtain ⟨_, hMeas, hBound, _⟩ := hMultiplier t htK
    refine (flight_frame_position_action (c := 0) hMeas hBound (hd i) (hi i)
      (fun x => (zero_add _).trans (he i x)) hInput).mono ?_
    intro k hk
    simpa only [flightFrameSpatialProduct, zero_mul, zero_add] using hk
  have hKernel := hY d (fun i => ⟨hd i, hi i⟩) he
  apply Subtype.ext
  apply frameRep_ext
  change frameRep (Y u).val =ᵐ[volume] frameRep (V w).val
  filter_upwards [hKernel u, hV w, ae_all_iff.mpr hCols] with k hRead hWrite hEntries
  exact hRead.trans ((congrArg (radialMeshFibreProjection k) (funext hEntries)).symm.trans hWrite.symm)

end QG.Scalar.Fields
