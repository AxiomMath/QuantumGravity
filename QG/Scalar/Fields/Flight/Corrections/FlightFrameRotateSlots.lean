import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateIntegral
import QG.Scalar.Fields.Flight.Columns.FlightFrameSlotProjection
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFillingGateCovariance

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

def flightFrameRotateLp (R : Rot) : FourierLp →ₗᵢ[ℂ] FourierLp :=
  Lp.compMeasurePreservingₗᵢ ℂ R.symm R.symm.measurePreserving

def flightFrameRotateSlots (R : Rot) (u : Slots) : Slots := fun i =>
  ∑ j, componentRotation R i j • flightFrameRotateLp R (u j)

theorem flight_frame_rotate_lp (R : Rot) (u : FourierLp) :
    ⇑(flightFrameRotateLp R u) =ᵐ[volume] fun k => u (R.symm k) := by
  exact Lp.coeFn_compMeasurePreserving u R.symm.measurePreserving

theorem flight_frame_rotate_slots (R : Rot) (u : Slots) :
    (fun k i => flightFrameRotateSlots R u i k) =ᵐ[volume]
      QG.Scalar.Laboratory.facePastRotateAmp R (fun k i => u i k) := by
  have hSlot (i : Component) : (fun k => flightFrameRotateSlots R u i k) =ᵐ[volume]
      fun k => QG.Scalar.Laboratory.facePastRotateAmp R (fun k j => u j k) k i := by
    let w (j : Component) := componentRotation R i j • flightFrameRotateLp R (u j)
    have hEntry (j : Component) : ⇑(w j) =ᵐ[volume]
        fun k => componentRotation R i j * u j (R.symm k) := by
      filter_upwards [Lp.coeFn_smul (componentRotation R i j) (flightFrameRotateLp R (u j)),
        flight_frame_rotate_lp R (u j)] with k hScale hRot
      change w j k = (componentRotation R i j) • flightFrameRotateLp R (u j) k at hScale
      rw [hScale, hRot, smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ w, ae_all_iff.mpr hEntry] with k hSum hEntries
    change (∑ j, w j) k = (componentRotation R).mulVec (fun j => u j (R.symm k)) i
    rw [hSum, Finset.sum_apply, Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_congr rfl (fun j _ => hEntries j)
  exact (ae_all_iff.mpr hSlot).mono (fun _ hk => funext hk)

theorem flight_frame_rotate_in {V : In}
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (R : Rot) (u : Slots) :
    frameRep (V (flightFrameRotateSlots R u)).val =ᵐ[volume]
      QG.Scalar.Laboratory.facePastRotateAmp R (frameRep (V u).val) := by
  have hBack := R.symm.measurePreserving.quasiMeasurePreserving.ae (hV u)
  filter_upwards [hV (flightFrameRotateSlots R u), flight_frame_rotate_slots R u, hBack,
    Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hProject hSlots hBack hk
  have hNonzero : R.symm k ≠ 0 :=
    fun he => hk (R.symm.injective (he.trans (map_zero R.symm).symm))
  rw [hProject]
  change radialMeshFibreProjection k (fun i => flightFrameRotateSlots R u i k) =
    (componentRotation R).mulVec (frameRep (V u).val (R.symm k))
  rw [hSlots]
  change radialMeshFibreProjection k ((componentRotation R).mulVec (fun i => u i (R.symm k))) =
    (componentRotation R).mulVec (frameRep (V u).val (R.symm k))
  change frameRep (V u).val (R.symm k) =
    radialMeshFibreProjection (R.symm k) (fun i => u i (R.symm k)) at hBack
  rw [hBack]
  simpa only [R.apply_symm_apply] using
    QG.Scalar.Measurements.Stations.pilotGrazingRotateScreen R hNonzero (fun i => u i (R.symm k))

theorem flight_frame_rotate_out {U : Out}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (R : Rot) {u v : amplitudeSpace}
    (hv : frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R (frameRep u.val)) :
    U v = flightFrameRotateSlots R (U u) := by
  funext i
  apply Lp.ext
  have hBack : ∀ᵐ k ∂volume, ∀ j, U u j (R.symm k) = frameRep u.val (R.symm k) j :=
    R.symm.measurePreserving.quasiMeasurePreserving.ae (ae_all_iff.mpr (hU u))
  filter_upwards [hU v i, hv, flight_frame_rotate_slots R (U u), hBack]
    with k hRead hRotate hSlots hBack
  rw [hRead, congrFun hSlots i]
  change frameRep v.val k i = (componentRotation R).mulVec (fun j => U u j (R.symm k)) i
  rw [funext hBack]
  exact congrFun hRotate i

open private rotateConvolution_conj from QG.Scalar.Measurements.Survey.Launches.PilotGrazingRotateConvolution

theorem flight_frame_rotate_mate (R : Rot) (u : Slots) :
    (fun j => flightFrameJ (flightFrameRotateSlots R u j)) =
      flightFrameRotateSlots R (fun j => flightFrameJ (u j)) := by
  let J (v : Slots) : Slots := fun j => flightFrameJ (v j)
  have hBack : ∀ᵐ k ∂volume, ∀ j, J u j (R.symm k) = conj (u j (-(R.symm k))) :=
    R.symm.measurePreserving.quasiMeasurePreserving.ae
      (ae_all_iff.mpr (fun j : Component => flight_frame_J.1.1 (u j)))
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  have hSlotsNeg := hNeg.ae (flight_frame_rotate_slots R u)
  funext i
  apply Lp.ext
  filter_upwards [flight_frame_J.1.1 (flightFrameRotateSlots R u i), hSlotsNeg,
    flight_frame_rotate_slots R (J u), hBack] with k hJ hSlotsNeg hSlots hBack
  change flightFrameJ (flightFrameRotateSlots R u i) k = flightFrameRotateSlots R (J u) i k
  change (fun j => flightFrameRotateSlots R u j (-k)) =
    QG.Scalar.Laboratory.facePastRotateAmp R (fun k j => u j k) (-k) at hSlotsNeg
  rw [hJ, congrFun hSlotsNeg i, congrFun hSlots i]
  simp only [QG.Scalar.Laboratory.facePastRotateAmp, Matrix.mulVec_apply_eq_sum, map_sum, map_mul,
    rotateConvolution_conj, map_neg, hBack]

end QG.Scalar.Fields
