import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneProfile
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetMatrix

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

theorem flight_frame_profile_form {ι κ : Type*}
    (c : Constants) (z : Space3 → Jet) (x : Space3)
    {F : Matrix (Index) ι ℂ} {G : Matrix (Index) κ ℂ} (i : ι) (j : κ)
    (a b : ℂ) (v w : Rate)
    (hv : ∀ r, flightFrameJetWeight r ≠ 0 → v r = 0)
    (hw : ∀ r, flightFrameJetWeight r ≠ 0 → w r = 0)
    (hF : ∀ r, flightFrameJetWeight r = 0 → F r i = a * v r)
    (hG : ∀ r, flightFrameJetWeight r = 0 → G r j = b * w r) :
    (Fᴴ * (flightFrameJetPrincipal c z x * G)) i j =
      conj a * b * (fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (z x)
        (flightFrameJetSum c w) (flightFrameJetSum c v) : ℝ) := by
  have hessian :
      fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (z x)
        (flightFrameJetSum c w) (flightFrameJetSum c v) =
        ∑ r, ∑ s, v r * w s * flightFrameJetEntry c z r s x := by
    simp only [flightFrameJetSum, map_sum, map_smul, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, Finset.mul_sum, flightFrameJetEntry]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, hessian,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hr : flightFrameJetWeight r = 0
  · by_cases hs : flightFrameJetWeight s = 0
    · simp only [flightFrameJetPrincipal, Matrix.of_apply, hr, hs, add_zero, ite_eq_left,
        hF r hr, hG s hs, map_mul, Complex.conj_ofReal]
      ring
    · simp [flightFrameJetPrincipal, hr, hs, hw s hs]
  · simp [flightFrameJetPrincipal, Nat.add_eq_zero_iff, hr, hv r hr]

end QG.Scalar.Fields
