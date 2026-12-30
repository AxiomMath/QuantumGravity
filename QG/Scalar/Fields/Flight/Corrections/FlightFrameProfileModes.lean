import QG.Scalar.Fields.Flight.Corrections.FlightFramePolar
import QG.Scalar.Fields.Flight.Corrections.FlightFrameProfileScreen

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

theorem flight_frame_profile_modes {k : Space3} (hk : k ≠ 0)
    (ψ : ℝ) (s : Bool) (i : Component) (r : Index) (hr : flightFrameJetWeight r = 0) :
    flightFrameModes ψ k s r i = Complex.I / (Real.sqrt ‖k‖ : ℂ) *
      (flightFramePlaneProfile ψ k s (flightFrameScreenRow k i) r : ℂ) := by
  have hSquare : (Real.sqrt ‖k‖ : ℂ)^2 = (‖k‖ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg k)]
  have hRoot : (Real.sqrt ‖k‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)).ne'
  have hCancel : (Real.sqrt ‖k‖ : ℂ)⁻¹ * (‖k‖ : ℂ) = (Real.sqrt ‖k‖ : ℂ) := by
    rw [← hSquare, pow_two, ← mul_assoc, inv_mul_cancel₀ hRoot, one_mul]
  have hRecover (ε q x : ℂ) :
      Complex.I / (Real.sqrt ‖k‖ : ℂ) * (-ε * (‖k‖ : ℂ) * q * x) =
        -ε * Complex.I * (Real.sqrt ‖k‖ : ℂ) * q * x := by
    rw [div_eq_mul_inv]
    calc
      _ = -ε * Complex.I * ((Real.sqrt ‖k‖ : ℂ)⁻¹ * (‖k‖ : ℂ)) * q * x := by ring
      _ = _ := by rw [hCancel]
  have hMomentum (b : Bool) (j : Component) :
      (flightFrameFreePlane b k * flightFramePolar ψ k b s) (.inl j) i =
        ((if b then Complex.I else -Complex.I) * (Real.sqrt ‖k‖ : ℂ)) *
          flightFramePolar ψ k b s j i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [flightFrameFreePlane]
    · intro a _ haj
      simp [flightFrameFreePlane, haj.symm]
  have hRate (b : Bool) (j : Component) (a : Axis) :
      (flightFrameFreePlane b k * flightFramePolar ψ k b s) (.inr (.inl j,some a)) i =
        ((k a : ℂ) * Complex.I * (Real.sqrt ‖k‖ : ℂ)⁻¹) *
          flightFramePolar ψ k b s j i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [flightFrameFreePlane]
    · intro t _ htj
      simp [flightFrameFreePlane, htj.symm]
  rcases r with j | ⟨j | j, _ | a⟩
  · simp only [flightFrameModes, Matrix.sum_apply, Fintype.sum_bool, hMomentum,
      flightFramePlaneProfile, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv,
      flight_frame_screen_row, hRecover]
    cases s <;> simp [flightFramePolar, flightFramePolarWeight, flightFramePolarity] <;> ring
  · simp [flightFrameJetWeight] at hr
  · simp only [flightFrameModes, Matrix.sum_apply, Fintype.sum_bool, hRate,
      flightFramePlaneProfile, Complex.ofReal_mul, flight_frame_screen_row]
    cases s <;> simp [flightFramePolar, flightFramePolarWeight, div_eq_mul_inv] <;> ring
  · simp [flightFrameJetWeight] at hr
  · simp [flightFrameModes, Matrix.sum_apply, Matrix.mul_apply,
      flightFrameFreePlane, flightFramePlaneProfile]

theorem flight_frame_profile_auxiliary (k : Space3) (i : AuxiliarySlot)
    (r : Index) (hr : flightFrameJetWeight r = 0) :
    flightFrameAuxPlane k r i =
      Complex.I * (flightFrameAuxProfile k (Pi.single i 1) r : ℂ) := by
  rcases r with j | ⟨j | j, _ | a⟩
  · simp [flightFrameAuxPlane, flightFrameAuxProfile]
  · simp [flightFrameJetWeight] at hr
  · simp [flightFrameAuxPlane, flightFrameAuxProfile]
  · simp [flightFrameJetWeight] at hr
  · by_cases hji : j = i
    · subst j
      simp [flightFrameAuxPlane, flightFrameAuxProfile, mul_comm]
    · simp [flightFrameAuxPlane, flightFrameAuxProfile, hji]

end QG.Scalar.Fields
