import QG.Scalar.Fields.Flight.Columns.FlightFrameJetProduct
import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxPrincipal
import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxColumn

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open scoped Matrix

variable {ι κ : Type*}

local notation "AuxOp" => Matrix (Index) AuxiliarySlot (Op)
local notation "AuxPlane" => Matrix (Index) AuxiliarySlot ℂ
local notation "FreeOp" => Matrix (Index) Component (Op)
local notation "FreePlane" => Matrix (Index) Component ℂ

local notation "AuxMatrix" => Matrix AuxiliarySlot AuxiliarySlot (Op)
local notation "AuxValues" => Matrix AuxiliarySlot AuxiliarySlot ℂ

variable {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

def flightFrameAuxHessian (c : Constants) (z : Space3 → Jet) (l : ℝ) : AuxMatrix :=
  (flightFrameAuxColumn l)ᴴ * (flightFrameJetMatrix c z l * flightFrameAuxColumn l)

theorem flight_frame_jet_det {P : DensityValues}
    (h : ∃ ψ > (0:ℝ), P.metric = ψ^4 • (1:Mat3)) : 0 < P.metric.det := by
  obtain ⟨ψ,hψ,hP⟩ := h
  rw [hP,Matrix.det_smul,Matrix.det_one,mul_one]
  positivity

theorem flight_frame_aux_hessian (hI : IsOpen I) (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0)) :
    FlightFrameMatrix I 2 (fun t => flightFrameAuxHessian c (z t))
      (fun t x => flightFramePlaneK c (H t x)) (flightFramePlaneK c flatValues) := by
  have h := (flight_frame_aux_column hI).pair (flight_frame_aux_column hI) hI hA
  dsimp only at h
  rw [one_add_one_eq_two] at h
  refine h.congr (fun _ _ _ _ => rfl) ?_ ?_
  · intro t ht x k _
    obtain ⟨A,hz'⟩ := hz t ht x
    exact (flight_frame_aux_principal c x k (flight_frame_jet_det (hH t ht x)) hz').symm
  intro k _
  have h₀ : 0 < flatValues.metric.det := by simp [flatValues]
  have he : (0:RateIndex → ℝ) = zeroRates.entry := by
    funext j
    rcases j with ⟨a,b,d⟩ | ⟨a,b⟩ | ⟨⟩ | a | a | ⟨a,b⟩ <;> rfl
  exact (flight_frame_aux_principal c (z := fun _ => (flatValues.coords,0)) 0 k h₀
    (A := zeroRates) (by rw [he])).symm

end QG.Scalar.Fields
