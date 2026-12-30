import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneProfile

import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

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

open private screenCoordinate_conj from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

theorem flight_frame_screen_row (k : Space3) (i j : Component) :
    (flightFrameScreenRow k i j : ℂ) = screenCoordinate i k j := by
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im (screenCoordinate_conj i j k)
    rw [Complex.conj_im] at h
    change 0 = (screenCoordinate i k j).im
    linarith

theorem flight_frame_profile_tt (k : Space3) (i : Component) :
    FlightFrameTT (fun a => k a) (flightFrameTensor (flightFrameScreenRow k i)) := by
  obtain ⟨hSym, hTrace, hCross⟩ := screenCoordinate_screen i k
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [Matrix.IsSymm]
    apply Matrix.ext
    intro a b
    change flightFrameScreenRow k i (tt b a) = flightFrameScreenRow k i (tt a b)
    apply Complex.ofReal_injective
    simpa only [flight_frame_screen_row] using hSym b a
  · apply Complex.ofReal_injective
    change (↑(∑ a, flightFrameScreenRow k i (tt a a)) : ℂ) = ↑(0 : ℝ)
    simpa only [Complex.ofReal_sum, Complex.ofReal_zero, flight_frame_screen_row] using hTrace
  · apply Complex.ofReal_injective
    change (↑(∑ a, k a * flightFrameScreenRow k i (tt a j)) : ℂ) = ↑(0 : ℝ)
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero,
      flight_frame_screen_row] using hCross j

theorem flight_frame_profile_inner {k : Space3} (hk : k ≠ 0) (i j : Component) :
    let u := flightFrameScreenRow k i
    let v := flightFrameScreenRow k j
    dot3 (flightFrameTensor u) (flightFrameTensor v) + u sc * v sc =
      flightFrameScreenRow k j i := by
  intro u v
  have h := screenCoordinate_pair hk (screenCoordinate_screen j k) i
  simp only [screenCoordinate_conj] at h
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_unique] at h
  change (∑ a, ∑ b, screenCoordinate i k (tt a b) * screenCoordinate j k (tt a b)) +
    screenCoordinate i k sc * screenCoordinate j k sc = screenCoordinate j k i at h
  apply Complex.ofReal_injective
  simpa only [dot3, flightFrameTensor, Matrix.of_apply, u, v, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_mul, flight_frame_screen_row] using h

end QG.Scalar.Fields
