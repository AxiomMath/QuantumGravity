import QG.Scalar.Fields.Flight.Corrections.FlightFrameProfileForm
import QG.Scalar.Fields.Flight.Corrections.FlightFrameProfilePair
import QG.Scalar.Fields.Flight.Corrections.FlightFrameProfileModes

/-! The projected, normalized columns annihilate the auxiliary
principal equations on the conformal orbit. Their remaining pairings
give the two physical cone frequencies. -/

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

private theorem mode_zero (ψ : ℝ) (k : Space3) (b : Bool) (i : Component) (r : Index)
    (hr : flightFrameJetWeight r ≠ 0) :
    flightFramePlaneProfile ψ k b (flightFrameScreenRow k i) r = 0 := by
  rcases r with j | ⟨j,_|a⟩ <;> simp [flightFrameJetWeight] at hr
  cases j <;> rfl

private theorem aux_zero (k : Space3) (i : AuxiliarySlot) (r : Index)
    (hr : flightFrameJetWeight r ≠ 0) :
    flightFrameAuxProfile k (Pi.single i 1) r = 0 := by
  rcases r with j | ⟨j,_|a⟩ <;> simp [flightFrameJetWeight] at hr
  cases j <;> rfl

private theorem mode_norm {k : Space3} (hk : k ≠ 0) :
    let a := Complex.I / (Real.sqrt ‖k‖ : ℂ)
    conj a * a * (‖k‖ : ℂ) = 1 := by
  intro a
  have hs : (Real.sqrt ‖k‖ : ℂ)^2 = (‖k‖:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (norm_nonneg _)]
  simp only [a,map_div₀,Complex.conj_I,Complex.conj_ofReal,div_mul_div_comm,
    neg_mul,← pow_two,Complex.I_sq,neg_neg,hs]
  rw [one_div,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hk).ne')]

theorem flight_frame_mode_equation (c : Constants) (z : Space3 → Jet) (x : Space3)
    (H : DensityValues) (hψ : 0 < flightFrameRoot H)
    (hH : H.metric = (flightFrameRoot H)^4 • (1:Mat3))
    (A : DensityRates) (hz : z x = (H.coords,A.entry))
    {k : Space3} (hk : k ≠ 0) :
    let M := flightFrameJetPrincipal c z x
    let F := flightFrameModes (flightFrameRoot H) k
    (∀ b, (flightFrameAuxPlane k)ᴴ * (M * F b) = 0) ∧
    ∀ s b, (F s)ᴴ * (M * F b) = if s = b then
        (2 * flightFrameCone H (flightFramePolarity b • k)) • flightFrameProjector k else 0 := by
  intro M F
  let ψ := flightFrameRoot H
  let a := Complex.I / (Real.sqrt ‖k‖ : ℂ)
  constructor
  · intro b
    apply Matrix.ext
    intro i j
    have h := flight_frame_profile_form (F := flightFrameAuxPlane k) (G := F b)
      c z x i j Complex.I a _ _ (aux_zero k i) (mode_zero ψ k b j)
      (flight_frame_profile_auxiliary k i) (flight_frame_profile_modes hk ψ b j)
    refine h.trans ?_
    rw [hz,flight_frame_profile_constraint c H hψ hH A k b j,Complex.ofReal_zero,mul_zero]
    rfl
  intro s b
  apply Matrix.ext
  intro i j
  have h := flight_frame_profile_form (F := F s) (G := F b) c z x i j a a _ _
    (mode_zero ψ k s i) (mode_zero ψ k b j) (flight_frame_profile_modes hk ψ s i)
    (flight_frame_profile_modes hk ψ b j)
  refine h.trans ?_
  rw [hz,flight_frame_profile_pair c H hψ hH A hk s b i j]
  split
  · rw [Matrix.smul_apply,flightFrameProjector,Matrix.of_apply,smul_eq_mul]
    have h₁ : conj a * a * (‖k‖:ℂ) = 1 := mode_norm hk
    rw [mul_comm (2:ℂ) (‖k‖:ℂ)]
    simp only [← mul_assoc,h₁,one_mul]
  rw [mul_zero]
  rfl

end QG.Scalar.Fields
