import QG.Scalar.Fields.Flight.Columns.FlightFrameDynamic
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealMask

/-! The screened Schur complement, with the physical factor −i/2,
is an infinitesimal symplectic operator at each finite scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul

def flightFrameNormalized (c : Constants) (z : Space3 → Jet) (H : Space3 → DensityValues)
    (m : ℕ) (l : ℝ) : Split :=
  flightFrameDynamic (fun a b => flightFrameReduced c z H m a b l)

theorem flight_frame_dynamic_hamiltonian (R : Bool → Bool → Block)
    (h : ∀ s b, star (R s b) = R b s ∧ (R s b).map flightFrameFlip = R (!s) (!b)) :
    FlightFrameHamiltonian (flightFrameDynamic R) := by
  obtain ⟨hS,hr,hs⟩ := flight_frame_screen_op_exact
  let a : ℂ := -Complex.I / 2
  have ha : conj a = -a := by simp [a,Complex.conj_ofNat,neg_div]
  let X := fun s b => S * R s b * S
  have hAdj (s b) : (X s b)ᴴ = X b s := by
    have he : (R s b)ᴴ = R b s := (h s b).1
    have heS : Sᴴ = S := hS
    simp only [X,Matrix.conjTranspose_mul,he,heS,Matrix.mul_assoc]
  have hRef (s b) : (X s b).map flightFrameFlip = X (!s) (!b) := by
    simp only [X,flight_frame_matrix_flip_mul,hr,(h s b).2]
  have starScale (M : Block) : (a • M)ᴴ = conj a • Mᴴ := by
    apply Matrix.ext
    intro i j
    change star (a • M j i) = conj a • star (M j i)
    rw [star_smul,Complex.star_def]
  refine ⟨?_,?_,?_⟩
  · intro s
    unfold flightFrameDynamic
    rw [flight_frame_mul_scale,flight_frame_scale_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      hs,Matrix.mul_assoc _ S S,hs]
  · change (a • X false false)ᴴ = -(a • X false false)
    rw [starScale,hAdj,ha]
    apply Matrix.ext
    intro i j
    apply ContinuousLinearMap.ext
    intro u
    exact neg_smul a (X false false i j u)
  change (a • X false true)ᴴ.map flightFrameFlip = a • X false true
  rw [starScale,hAdj]
  have hf (M : Block) : (conj a • M).map flightFrameFlip = a • M.map flightFrameFlip := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply,Matrix.smul_apply,flight_frame_flip_scale,starRingEnd_self_apply]
    rfl
  rw [hf,hRef]
  rfl

theorem flight_frame_normalized
    (hI : IsOpen I)
    (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j)) (m : ℕ) (t : E) (ht : t ∈ I) {l : ℝ} (hl : 2 ≤ l) :
    FlightFrameHamiltonian (flightFrameNormalized c (z t) (H t) m l) :=
  flight_frame_dynamic_hamiltonian _ fun s b =>
    (flight_frame_reduced hI hH hz hA hN m s b).2 t ht hl

end QG.Scalar.Fields
