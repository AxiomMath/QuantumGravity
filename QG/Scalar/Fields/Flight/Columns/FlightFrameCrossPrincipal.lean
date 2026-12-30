import QG.Scalar.Fields.Flight.Columns.FlightFrameCrossPlane
import QG.Scalar.Fields.Flight.Columns.FlightFrameCrossJet
import QG.Scalar.Fields.Flight.Columns.FlightFrameFreeColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrix

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Matrix QG.Geometry.Hamiltonian Boson.TensorTests

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

theorem flight_frame_cross_principal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} {c : Constants} {z : E → Space3 → Jet}
    (hI : IsOpen I)
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0)) (s b : Bool) :
    let F := flightFrameFreeColumn
    let P := flightFrameFreePlane
    FlightFrameMatrix I 0 (fun t l => (F s l)ᴴ * (flightFrameCrossJet c (z t) * F b l))
      (fun t x k => (P s k)ᴴ * (flightFrameCrossPlane c (z t) x * P b k)) 0 := by
  intro F P i j
  have hCross (r a : Index) (h : flightFrameJetWeight r = 0 ∧ flightFrameJetWeight a = 1) :
      FlightFramePrincipal I 0 (fun t _ => flightFrameCrossJet c (z t) r a)
        (fun t x _ => flightFrameCrossPlane c (z t) x r a) 0 := by
    have hFlat := flight_frame_jet_flat c r a (by rw [h.1, h.2]; decide)
    have hExpansion := (hA r a).expansion hI
    rw [hFlat] at hExpansion
    have hPosition : FlightFramePrincipal I 0
        (fun t _ => flightFramePositionOp (fun x => (flightFrameJetEntry c (z t) r a x : ℂ)))
        (fun t x _ => (flightFrameJetEntry c (z t) r a x : ℂ)) 0 :=
      ⟨_,by simpa only [Complex.ofReal_zero, Pi.zero_def] using hExpansion,fun _ _ _ _ _ => rfl⟩
    refine hPosition.congr ?_ ?_ (fun _ _ => rfl)
    · intro t _ _ _
      simp only [flightFrameCrossJet, Matrix.of_apply, ite_eq_left h]
    · intro t _ x _ _
      simp only [flightFrameCrossPlane, Matrix.of_apply, ite_eq_left h]
  have hs := flight_frame_free_column hI s
  have hb := flight_frame_free_column hI b
  have hTerm (r a : Index) : FlightFramePrincipal I 0
      (fun t l => star (F s l r i) * (flightFrameCrossJet c (z t) r a * F b l a j))
      (fun t x k => conj (P s k r i) * (flightFrameCrossPlane c (z t) x r a * P b k a j)) 0 := by
    by_cases h : flightFrameJetWeight r = 0 ∧ flightFrameJetWeight a = 1
    · have hLeft := (hs r i).2
      have hRight := (hb a j).1
      rw [h.1, Nat.cast_zero, sub_zero] at hLeft
      rw [h.2, Nat.cast_one] at hRight
      have hProduct := hLeft.mul ((hCross r a h).mul hRight hI) hI
      rw [show (1/2 : ℝ) + (0 + (1/2 - 1)) = 0 by norm_num] at hProduct
      simpa only [Pi.mul_apply, Pi.zero_apply, zero_mul, mul_zero] using hProduct
    · simp only [flightFrameCrossJet, flightFrameCrossPlane, Matrix.of_apply,
        ite_eq_right h, zero_mul, mul_zero]
      exact .zero hI
  have hSum := FlightFramePrincipal.sum hI (fun r => FlightFramePrincipal.sum hI (hTerm r))
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Finset.mul_sum,
    Pi.zero_apply, Matrix.zero_apply, Finset.sum_const_zero] using hSum

end QG.Scalar.Fields
