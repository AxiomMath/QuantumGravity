import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMatrixFit
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeResponsePrice

/-! The forced physical response retains a two-direction Gaussian
expansion in each slot, before applying the physical projection. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Matrix QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Data" => (Index) → FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

theorem flight_frame_time_response_fit (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    (m : ℕ) (V : In) (i : Config) (a : Axis)
    {f : E → ℝ → Space3 → Space3 → FourierLp} (hf : FlightFrameTimeFit K f) :
    ∃ Y : E → ℝ → Space3 → Space3 → Slots,
      (∀ j, FlightFrameTimeFit K (fun t l y p => Y t l y p j)) ∧
      ∀ t l y p, V (Y t l y p) =
        flightFrameTimeResponse c (z t) (H t) m l V i a (f t l y p) := by
  let R := fun t l y p => flightFrameTimeForce i a (f t l y p)
  have hR (j : Index) : FlightFrameTimeFit K (fun t l y p => R t l y p j) := by
    by_cases hj : j = .inr (i,some a)
    · refine (hf.add (hf.mirror hK)).congr ?_
      intro t _ l _ y p
      simp only [R,flightFrameTimeForce,flightFrameTimeSource,hj,Pi.single_eq_same]
    refine FlightFrameTimeModes.zero.fit.congr ?_
    intro t _ l _ y p
    simp only [R,flightFrameTimeForce,flightFrameTimeSource,Pi.single_eq_of_ne hj,Pi.zero_apply]
  let D := flightFrameAuxColumn
  let S := fun t => flightFrameConstraint c (z t) (H t) m
  let q := fun t l y p => flightFrameAct (D l)ᴴ (R t l y p)
  let v := fun t l y p => flightFrameTimeTrial c (z t) (H t) m l (R t l y p)
  let X := fun t l y p => flightFrameAct (D l) (v t l y p)
  let Y := fun t l y p => flightFrameTimeResidual c (z t) (H t) m l (R t l y p)
  let Z := fun t l y p => flightFrameAct (flightFrameFreeColumn false l)ᴴ (Y t l y p)
  have hD := flight_frame_aux_column hI
  have hS := (flight_frame_constraint hI hH hz hA hN m).1
  have hq := flight_frame_time_matrix_fit (P := fun _ l => (D l)ᴴ) (v := R) hI hK hKI
    (fun i j => ⟨_,_,_,(hD j i).2⟩) hR
  have hu := flight_frame_time_matrix_fit (P := S) (v := q) hI hK hKI
    (fun i j => ⟨_,_,_,hS i j⟩) hq
  have hv (j) : FlightFrameTimeFit K (fun t l y p => v t l y p j) := by
    refine ((hu j).width (fun _ => (-1:ℂ)) (D := ‖(-1:ℂ)‖) (fun _ _ => le_rfl)).congr ?_
    intro t _ l _ y p
    rw [neg_one_smul]
    rfl
  have hX := flight_frame_time_matrix_fit (P := fun _ l => D l) (v := v) hI hK hKI
    (fun i j => ⟨_,_,_,(hD i j).1⟩) hv
  have hLoad := flight_frame_time_matrix_fit (P := fun t => flightFrameJetMatrix c (z t))
    (v := X) hI hK hKI (fun i j => ⟨_,_,_,flight_frame_jet_matrix hI hA i j⟩) hX
  have hY (j) : FlightFrameTimeFit K (fun t l y p => Y t l y p j) := (hLoad j).add (hR j)
  have hFree := flight_frame_free_column hI false
  have hZ := flight_frame_time_matrix_fit (P := fun _ l => (flightFrameFreeColumn false l)ᴴ)
    (v := Y) hI hK hKI (fun i j => ⟨_,_,_,(hFree j i).2⟩) hY
  exact ⟨fun t l y p => (-Complex.I/2) • Z t l y p,
    fun j => (hZ j).width (fun _ => -Complex.I/2) (D := ‖-Complex.I/2‖)
      (fun _ _ => le_rfl),fun _ _ _ _ => rfl⟩

end QG.Scalar.Fields
