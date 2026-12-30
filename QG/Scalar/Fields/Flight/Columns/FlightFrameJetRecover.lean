import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxForce
import QG.Scalar.Fields.Flight.Columns.FlightFrameFourierTests
import QG.Scalar.Fields.Flight.Columns.FlightFramePowerAlgebra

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

theorem flight_frame_jet_recover {l L : ℝ} (hl : 2 ≤ l) (hL : 0 ≤ L)
    (H : (Index) → FourierLp) (A : (Index) → FourierLp) (b : ℂ)
    (he : ∀ i, flightFrameJetScale l i • H i = b • A i)
    (hT : ∀ i, ‖A i - flightFrameBandCut l (A i)‖ ≤ L)
    (hD : ∀ i, ‖flightFrameAct (flightFrameAuxColumn l)ᴴ A i‖ ≤ L) :
    (∀ i, ‖H i - flightFrameBandCut l (H i)‖ ≤ l^2*‖b‖*L) ∧
    (∀ i, ‖flightFrameLoadForce l H (.inr i)‖ ≤ l^2*‖b‖*L) := by
  have hl₀ : 0 ≤ l := by linarith
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hSq : 1 ≤ l^2 := by nlinarith
  have hBound (m : ℕ) (hm : m ≤ 1) {x y : FourierLp}
      (h : ((l : ℂ)⁻¹)^(2*m) • x = b • y) (hy : ‖y‖ ≤ L) :
      ‖x‖ ≤ l^2 * ‖b‖ * L := by
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · simp only [mul_zero, pow_zero, one_smul] at h
      rw [h, norm_smul]
      calc
        ‖b‖ * ‖y‖ ≤ ‖b‖ * L := mul_le_mul_of_nonneg_left hy (norm_nonneg b)
        _ ≤ l^2 * (‖b‖ * L) := le_mul_of_one_le_left (mul_nonneg (norm_nonneg b) hL) hSq
        _ = l^2 * ‖b‖ * L := (mul_assoc ..).symm
    · have hScale : (l : ℂ)^2 * ((l : ℂ)⁻¹)^2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hlC, one_pow]
      have hx : x = (l : ℂ)^2 • (b • y) := calc
        x = (l : ℂ)^2 • (((l : ℂ)⁻¹)^2 • x) := by
          rw [smul_smul, hScale, one_smul]
        _ = (l : ℂ)^2 • (b • y) := congrArg (fun v : FourierLp => (l : ℂ)^2 • v) h
      rw [hx, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl₀,
        norm_smul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg l) (norm_nonneg b))
  refine ⟨?_, ?_⟩
  · intro i
    have hm : flightFrameJetWeight i ≤ 1 := by
      rcases i with j | ⟨j, _ | r⟩ <;> simp [flightFrameJetWeight]
    apply hBound (flightFrameJetWeight i) hm _ (hT i)
    change flightFrameJetScale l i • (H i - flightFrameBandCut l (H i)) =
      b • (A i - flightFrameBandCut l (A i))
    have hCut := congrArg (flightFrameBandCut l) (he i)
    simp only [map_smul] at hCut
    rw [smul_sub, smul_sub, he i, hCut]
  · intro i
    have hJet : (fun j => flightFrameJetScale l j • H j) = b • A := funext he
    have hForce := flight_frame_aux_force hl H i
    change flightFrameAct (flightFrameAuxColumn l)ᴴ (fun j => flightFrameJetScale l j • H j) i =
      ((l : ℂ)⁻¹)^2 • flightFrameLoadForce l H (.inr i) at hForce
    rw [hJet, (flight_frame_act_linear (flightFrameAuxColumn l)ᴴ A A b).2,
      Pi.smul_apply] at hForce
    exact hBound 1 (by decide) (by simpa only [mul_one] using hForce.symm) (hD i)

theorem flight_frame_jet_recover_free (c : Constants) {l L : ℝ} (hl : 2 ≤ l)
    (H : (Index) → FourierLp) (w : Slots)
    (hT : ∀ i, ‖H i - flightFrameBandCut l (H i)‖ ≤ L) :
    let u := fun i => H (.inl i) - flightFrameRestoredQ c l w i
    let v := fun i => flightFrameLoadForce l H (.inl i) + flightFrameRestoredP c l w i
    (∀ i, ‖u i - flightFrameBandCut l (u i)‖ ≤ L) ∧
    (∀ i, ‖v i - flightFrameBandCut l (v i)‖ ≤ L) := by
  intro u v
  let C := flightFrameBandCut l
  obtain ⟨_, _, _, _, _, _, _, hCP, hCQ, _⟩ := flight_frame_power_algebra hl
  have hp (x : FourierLp) : C (flightFrameP l x) = flightFrameP l x :=
    congrArg (fun T : Op => T x) hCP
  have hq (x : FourierLp) : C (flightFrameQ l x) = flightFrameQ l x :=
    congrArg (fun T : Op => T x) hCQ
  have hQ (i : Component) : C (flightFrameRestoredQ c l w i) = flightFrameRestoredQ c l w i := by
    unfold flightFrameRestoredQ
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, hq]
  have hP (i : Component) : C (flightFrameRestoredP c l w i) = flightFrameRestoredP c l w i := by
    unfold flightFrameRestoredP
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_smul, hp]
  have hForce (i : Config) :
      flightFrameLoadForce l H i - C (flightFrameLoadForce l H i) =
        H (.inr (i,none)) - C (H (.inr (i,none))) := by
    let S := ∑ r : Axis, (l : ℂ)^2 • flightFrameBandD l r (H (.inr (i,some r)))
    have hS : C S = S := by
      simp only [S, map_sum, map_smul]
      exact Finset.sum_congr rfl fun r _ =>
        congrArg ((l : ℂ)^2 • ·) ((flight_frame_band_skew hl r).2.2 _)
    change H (.inr (i,none)) - S - C (H (.inr (i,none)) - S) = _
    rw [map_sub, hS]
    abel
  refine ⟨?_, ?_⟩
  · intro i
    have h : u i - C (u i) = H (.inl i) - C (H (.inl i)) := by
      dsimp only [u]
      rw [map_sub, hQ]
      abel
    rw [h]
    exact hT (.inl i)
  · intro i
    have h : v i - C (v i) = H (.inr (.inl i,none)) - C (H (.inr (.inl i,none))) := by
      dsimp only [v]
      rw [map_add, hP, add_sub_add_right_eq_sub, hForce]
    rw [h]
    exact hT (.inr (.inl i,none))

end QG.Scalar.Fields
