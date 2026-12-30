import QG.Scalar.Fields.Flight.Corrections.FlightFramePolarSchur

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

local notation "JetOp" => Matrix (Index) (Index) (Op)
local notation "Data" => (Index) → FourierLp

variable {K : Set E}


theorem flight_frame_plane_reflect (c : Constants) (z : Space3 → Jet)
    (H : Space3 → DensityValues) (x : Space3)
    (k : Space3) (s b : Bool) :
    (flightFramePlaneReduced c z H s b x (-k)).map conj =
      flightFramePlaneReduced c z H (!s) (!b) x k := by
  have hM : (flightFrameJetPrincipal c z x).map conj = flightFrameJetPrincipal c z x := by
    apply Matrix.ext
    intro i j
    simp only [flightFrameJetPrincipal, Matrix.map_apply, Matrix.of_apply,
      apply_ite (starRingEnd ℂ), Complex.conj_ofReal, map_zero]
  have hConstraint : flightFramePlaneMatrix c (H x) (fun i => (-k) i) =
      flightFramePlaneMatrix c (H x) (fun i => k i) := by
    apply Matrix.ext
    intro i j
    simp only [flight_frame_plane_block, PiLp.neg_apply, neg_mul_neg]
  have hN : (flightFramePlaneN c (H x) (-k)).map conj = flightFramePlaneN c (H x) k := by
    unfold flightFramePlaneN
    rw [hConstraint]
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Complex.conj_ofReal]
  have hD : (flightFrameAuxPlane (-k)).map conj = flightFrameAuxPlane k := by
    apply Matrix.ext
    intro i j
    rcases i with a | ⟨a | a, r⟩
    · simp [flightFrameAuxPlane]
    · cases r <;> simp [flightFrameAuxPlane]
    · cases r <;> by_cases h : a = j <;> simp [flightFrameAuxPlane, h]
  have hFree (d : Bool) : (flightFrameFreePlane d (-k)).map conj = flightFrameFreePlane (!d) k := by
    apply Matrix.ext
    intro i j
    rcases i with a | ⟨a | a, r⟩
    · cases d <;> by_cases h : a = j <;> simp [flightFrameFreePlane, h]
    · cases r <;> by_cases h : a = j <;> simp [flightFrameFreePlane, h]
    · cases r <;> simp [flightFrameFreePlane]
  have hSub (A B : Mat) : (A - B).map conj = A.map conj - B.map conj := by
    apply Matrix.ext
    intro i j
    exact map_sub (starRingEnd ℂ) (A i j) (B i j)
  have hAdjoint {m n : Type} (A : Matrix m n ℂ) : Aᴴ.map conj = (A.map conj)ᴴ := by
    apply Matrix.ext
    intro i j
    rfl
  simp only [flightFramePlaneReduced, flightFrameSchur, hSub, Matrix.map_mul, hAdjoint, hM, hD, hN, hFree]

open Boson.TensorTests
open private screenCoordinate_conj_neg from QG.Scalar.Geometry.Normalization.Blocks

theorem flight_frame_polar_reflect (ψ : ℝ) (k : Space3) (s b : Bool) :
    (flightFramePolar ψ (-k) s b).map conj = flightFramePolar ψ k (!s) (!b) := by
  have hWeight (i : Component) : conj (flightFramePolarWeight ψ s b i) =
      flightFramePolarWeight ψ (!s) (!b) i := by
    cases s <;> cases b <;> simp [flightFramePolarWeight, Complex.conj_ofNat]
  apply Matrix.ext
  intro i j
  change conj (flightFramePolarWeight ψ s b i * screenCoordinate j (-k) i) =
    flightFramePolarWeight ψ (!s) (!b) i * screenCoordinate j k i
  rw [map_mul, hWeight, screenCoordinate_conj_neg]

end QG.Scalar.Fields
