import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandInstances
import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps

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

open private screenCoordinate_conj_neg from QG.Scalar.Geometry.Normalization.Blocks

theorem flight_frame_slot_projection {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (v : Slots) (b : Component) :
    U (V v) b = ∑ j, flightFrameMomentumOp (fun k => screenCoordinate j k b) (v j) := by
  let row (j : Component) :=
    flightFrameMomentumOp (fun k => screenCoordinate j k b) (v j)
  have hEntry (j : Component) : ⇑(row j) =ᵐ[volume] fun k => screenCoordinate j k b * v j k := by
    obtain ⟨hm, ⟨C, hC⟩, _, _, _⟩ := flight_frame_band_screen j b
    exact (flight_frame_momentum_op hm hC).2 (v j)
  apply Lp.ext
  filter_upwards [hU (V v) b, hV v, Lp.coeFn_finsetSum Finset.univ row, ae_all_iff.mpr hEntry]
    with k hRead hProject hSum hEntries
  change U (V v) b k = (∑ j, row j) k
  rw [hRead, hProject, hSum, Finset.sum_apply, radialMeshFibreProjection]
  exact Finset.sum_congr rfl (fun j _ => (mul_comm _ _).trans (hEntries j).symm)

theorem flight_frame_slot_mate {V : In}
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    {J : Mate} (hJ : ∀ u : FourierLp, ⇑(J u) =ᵐ[volume] fun k => conj (u (-k)))
    {v : Bool → Slots} {g : Bool → Amp}
    (hv : ∀ s i, ⇑(v s i) =ᵐ[volume] fun k => g s k i)
    (u : amplitudeSpace) :
    let w := fun s k => radialMeshFibreProjection k (g s k)
    frameRep (u + V (fun i => v false i + J (v true i))).val =ᵐ[volume]
      frameRep u.val + (w false + realMate (w true)) := by
  intro w
  let t (i : Component) := v false i + J (v true i)
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  have hCol (i : Component) :
      ⇑(t i) =ᵐ[volume] fun k => g false k i + conj (g true (-k) i) := by
    filter_upwards [Lp.coeFn_add (v false i) (J (v true i)), hv false i, hJ (v true i),
      hNeg.ae (hv true i)] with k hAdd hFalse hMate hTrue
    change v true i (-k) = g true (-k) i at hTrue
    change (v false i + J (v true i)) k = _
    rw [hAdd, Pi.add_apply, hFalse, hMate, hTrue]
  have hCols : ∀ᵐ k ∂volume, ∀ i, t i k = g false k i + conj (g true (-k) i) :=
    ae_all_iff.mpr hCol
  filter_upwards [frameRep_add u.val (V t).val, hV t, hCols] with k hAdd hProject hEntries
  change frameRep (u.val + (V t).val) k =
    frameRep u.val k + (w false k + realMate (w true) k)
  rw [hAdd, Pi.add_apply, hProject]
  congr 1
  funext b
  simp only [Pi.add_apply, realMate, w, radialMeshFibreProjection, map_sum, map_mul,
    screenCoordinate_conj_neg, hEntries, add_mul, Finset.sum_add_distrib]

end QG.Scalar.Fields
