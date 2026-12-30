import QG.Scalar.Fields.Flight.Columns.FlightFrameConstraint
import QG.Scalar.Fields.Flight.Columns.FlightFrameFreeColumn

/-! Eliminate the auxiliary coordinates using the same finite
symmetric solve on both frequency signs. The free operator keeps
the full expansion and the two exact symmetries. -/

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

local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ

local notation "AuxMatrix" => Matrix AuxiliarySlot AuxiliarySlot (Op)
local notation "AuxValues" => Matrix AuxiliarySlot AuxiliarySlot ℂ

variable {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

def flightFrameSchur {R : Type*} [Ring R] [StarRing R]
    (A : Matrix (Index) (Index) R) (D : Matrix (Index) AuxiliarySlot R)
    (S : Matrix AuxiliarySlot AuxiliarySlot R) (F G : Matrix (Index) Component R) :
    Matrix Component Component R :=
  Fᴴ * (A * G) - (Fᴴ * (A * D)) * (S * (Dᴴ * (A * G)))

theorem flight_frame_schur_star {R : Type*} [Ring R] [StarRing R]
    {A : Matrix (Index) (Index) R} (D : Matrix (Index) AuxiliarySlot R)
    {S : Matrix AuxiliarySlot AuxiliarySlot R} (hA : star A = A) (hS : star S = S)
    (F G : Matrix (Index) Component R) :
    star (flightFrameSchur A D S F G) = flightFrameSchur A D S G F := by
  change Aᴴ = A at hA
  change Sᴴ = S at hS
  change (flightFrameSchur A D S F G)ᴴ = _
  simp only [flightFrameSchur,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hA,hS,Matrix.mul_assoc]

def flightFrameReduced (c : Constants) (z : Space3 → Jet) (H : Space3 → DensityValues)
    (m : ℕ) (s b : Bool) (l : ℝ) : Block :=
  flightFrameSchur (flightFrameJetMatrix c z l) (flightFrameAuxColumn l)
    (flightFrameConstraint c z H m l) (flightFrameFreeColumn s l) (flightFrameFreeColumn b l)

def flightFramePlaneReduced (c : Constants) (z : Space3 → Jet) (H : Space3 → DensityValues)
    (s b : Bool) (x k : Space3) : Mat :=
  flightFrameSchur (flightFrameJetPrincipal c z x) (flightFrameAuxPlane k)
    (flightFramePlaneN c (H x) k) (flightFrameFreePlane s k) (flightFrameFreePlane b k)

theorem flight_frame_reduced (hI : IsOpen I)
    (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    (m : ℕ) (s b : Bool) :
    let z₀ := fun _ : Space3 => (flatValues.coords,(0 : RateIndex → ℝ))
    let R := fun t => flightFrameReduced c (z t) (H t) m
    FlightFrameMatrix I 1 (fun t => R t s b)
      (fun t => flightFramePlaneReduced c (z t) (H t) s b)
      (flightFramePlaneReduced c z₀ (fun _ => flatValues) s b 0) ∧
    ∀ t ∈ I, ∀ {l : ℝ}, 2 ≤ l →
      star (R t s b l) = R t b s l ∧
      (R t s b l).map flightFrameFlip = R t (!s) (!b) l := by
  intro z₀ R
  obtain ⟨hS,_,hReal⟩ := flight_frame_constraint hI hH hz hA hN m
  constructor
  · have hD := flight_frame_aux_column hI
    have hF := flight_frame_free_column hI s
    have hG := flight_frame_free_column hI b
    have h₁ := hF.pair hG hI hA
    have h₂ := (hF.pair hD hI hA).mul (hS.mul (hD.pair hG hI hA) hI) hI
    dsimp only at h₁ h₂
    rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num] at h₁
    rw [show (1:ℝ)/2 + 1 + (-2 + (1 + 1/2)) = 1 by norm_num] at h₂
    exact h₁.sub h₂ hI
  intro t ht l hl
  have hd (x) : 0 < (DensityValues.ofCoords (z t x).1).metric.det := by
    obtain ⟨a,ha⟩ := hz t ht x
    rw [ha]
    exact flight_frame_jet_det (hH t ht x)
  obtain ⟨hJ,hJ'⟩ := flight_frame_jet_real hI hA ht hd l
  obtain ⟨hs,hs',_⟩ := hReal t ht hl
  refine ⟨flight_frame_schur_star _ hJ hs _ _,?_⟩
  have hsub (A B : Block) :
      (A - B).map flightFrameFlip = A.map flightFrameFlip - B.map flightFrameFlip := by
    ext i j : 1
    exact map_sub flightFrameFlip (A i j) (B i j)
  simp only [R,flightFrameReduced,flightFrameSchur,hsub,flight_frame_matrix_flip_mul,
    flight_frame_matrix_flip_star,hJ',hs',flight_frame_free_flip hl,flight_frame_aux_real hl]

end QG.Scalar.Fields
