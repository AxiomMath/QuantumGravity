import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrix
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetMatrix

/-! Compose the two columns with the normalized Hessian. In
each contraction the row weights cancel before summing. -/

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

variable {c : Constants} {z : E → Space3 → Jet} {d e : ℝ}
  {D : ℝ → Matrix (Index) ι (Op)} {F : Space3 → Matrix (Index) ι ℂ}
  {R : ℝ → Matrix (Index) κ (Op)} {G : Space3 → Matrix (Index) κ ℂ}

theorem FlightFrameJetColumn.load (h : FlightFrameJetColumn I e R G)
    (hI : IsOpen I)
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (i : Index) (j : κ) :
    let z₀ := fun _ : Space3 => (flatValues.coords,(0 : RateIndex → ℝ))
    FlightFramePrincipal I (flightFrameJetWeight i + e)
      (fun t l => (flightFrameJetMatrix c (z t) l * R l) i j)
      (fun t x k => (flightFrameJetPrincipal c (z t) x * G k) i j)
      (fun k => (flightFrameJetPrincipal c z₀ 0 * G k) i j) := by
  intro z₀
  have hTerm (a : Index) : FlightFramePrincipal I (flightFrameJetWeight i + e)
      (fun t l => flightFrameJetMatrix c (z t) l i a * R l a j)
      (fun t x k => flightFrameJetPrincipal c (z t) x i a * G k a j)
      (fun k => flightFrameJetPrincipal c z₀ 0 i a * G k a j) := by
    have hs := (flight_frame_jet_matrix hI hA i a).mul (h a j).1 hI
    rw [show ((flightFrameJetWeight i + flightFrameJetWeight a : ℕ) : ℝ) +
      (e - flightFrameJetWeight a) = flightFrameJetWeight i + e by push_cast; ring] at hs
    exact hs
  simpa only [Matrix.mul_apply] using FlightFramePrincipal.sum hI hTerm

theorem FlightFrameJetColumn.pair (h : FlightFrameJetColumn I d D F)
    (g : FlightFrameJetColumn I e R G) (hI : IsOpen I)
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0)) :
    let z₀ := fun _ : Space3 => (flatValues.coords,(0 : RateIndex → ℝ))
    FlightFrameMatrix I (d+e)
      (fun t l => (D l)ᴴ * (flightFrameJetMatrix c (z t) l * R l))
      (fun t x k => (F k)ᴴ * (flightFrameJetPrincipal c (z t) x * G k))
      (fun k => (F k)ᴴ * (flightFrameJetPrincipal c z₀ 0 * G k)) := by
  intro z₀ i j
  have hTerm (a : Index) : FlightFramePrincipal I (d+e)
      (fun t l => star (D l a i) * (flightFrameJetMatrix c (z t) l * R l) a j)
      (fun t x k => conj (F k a i) * (flightFrameJetPrincipal c (z t) x * G k) a j)
      (fun k => conj (F k a i) * (flightFrameJetPrincipal c z₀ 0 * G k) a j) := by
    have hs := (h a i).2.mul (g.load hI hA a j) hI
    rw [show d - flightFrameJetWeight a + (flightFrameJetWeight a + e) = d + e by ring] at hs
    exact hs
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def] using
    FlightFramePrincipal.sum hI hTerm

end QG.Scalar.Fields
