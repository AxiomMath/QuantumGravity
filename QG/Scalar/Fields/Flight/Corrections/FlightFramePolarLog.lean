import QG.Scalar.Fields.Flight.Corrections.FlightFramePolar
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLeading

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

open Boson.TensorTests

local notation "Entries" => Component → ℝ
local notation "Rate" => (Index) → ℝ
local notation "Mat" => Matrix Component Component ℂ

open scoped Matrix

local notation "FreePlane" => Matrix (Index) Component ℂ
local notation "AuxPlane" => Matrix (Index) AuxiliarySlot ℂ

theorem flight_frame_polar_weight {ψ : ℝ} (hψ : 0 < ψ) (s b : Bool) (i : Component) :
    flightFramePolarWeight ψ s b i = (2:ℂ)⁻¹ *
      ((Real.exp (-flightFrameScale i * Real.log (ψ^4)) : ℂ) +
        (if s = b then 1 else (-1:ℂ)) * (Real.exp (flightFrameScale i * Real.log (ψ^4)) : ℂ)) := by
  have hHalfLog : (1 / 2 : ℝ) * Real.log (ψ^4) = ((2 : ℕ) : ℝ) * Real.log ψ := by
    rw [Real.log_pow]
    norm_num
    ring
  have hPos : Real.exp ((1 / 2 : ℝ) * Real.log (ψ^4)) = ψ^2 := by
    rw [hHalfLog, Real.exp_nat_mul, Real.exp_log hψ]
  have hNeg : Real.exp (-(1 / 2 : ℝ) * Real.log (ψ^4)) = (ψ^2)⁻¹ := by
    rw [neg_mul, Real.exp_neg, hPos]
  cases i <;>
    simp only [flightFramePolarWeight, flightFrameQScale, flightFrameScale, neg_neg,
      hPos, hNeg, Complex.ofReal_inv, inv_inv]

open private screenCoordinate_conj screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

theorem flight_frame_polar_projector (ψ : ℝ) (k : Space3) (s b : Bool) :
    let D : Mat := Matrix.diagonal (flightFramePolarWeight ψ s b)
    flightFramePolar ψ k s b = D * flightFrameProjector k ∧
    flightFramePolar ψ k s b = flightFrameProjector k * D ∧
    (flightFramePolar ψ k s b)ᴴ = flightFramePolar ψ k b s := by
  intro D
  have hComm (i j : Component) :
      flightFramePolarWeight ψ s b i * screenCoordinate j k i =
        screenCoordinate j k i * flightFramePolarWeight ψ s b j := by
    rcases i with ⟨i₁, i₂⟩ | i <;> rcases j with ⟨j₁, j₂⟩ | j
    · exact mul_comm _ _
    · simp [screenCoordinate]
    · simp [screenCoordinate]
    · exact mul_comm _ _
  have hReal (i : Component) : conj (flightFramePolarWeight ψ s b i) =
      flightFramePolarWeight ψ s b i := by
    by_cases h : s = b <;> simp [flightFramePolarWeight, h, Complex.conj_ofNat]
  have hSwap (i : Component) : flightFramePolarWeight ψ s b i =
      flightFramePolarWeight ψ b s i := by
    simp [flightFramePolarWeight, eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    simp [flightFramePolar, flightFrameProjector, D]
  · apply Matrix.ext
    intro i j
    simpa only [flightFramePolar, flightFrameProjector, Matrix.of_apply, Matrix.mul_diagonal, D]
      using hComm i j
  · apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, Complex.star_def, flightFramePolar, Matrix.of_apply,
      map_mul, hReal, screenCoordinate_conj, screenCoordinate_symmetric i j k]
    rw [← hSwap i, mul_comm (flightFramePolarWeight ψ s b j), ← hComm i j]

end QG.Scalar.Fields
