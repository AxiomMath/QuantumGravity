import QG.Scalar.Fields.Flight.Columns.FlightFrameRestoreSpectra
import QG.Scalar.Fields.Flight.Columns.FlightFrameSpatialRead
import QG.Scalar.Fields.Flight.Columns.FlightFrameCutGradient
import QG.Scalar.Fields.Flight.Columns.FlightFrameStrongScalar

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

open private radial_inverseReal_congr from QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrum

def flightFrameQ (l : ℝ) : Op :=
  flightFrameMomentumOp (flightFrameCutMultiplier (fun k => (Real.sqrt ‖k‖ : ℂ)⁻¹) l)

def flightFrameP (l : ℝ) : Op :=
  flightFrameMomentumOp (flightFrameCutMultiplier (fun k => (Real.sqrt ‖k‖ : ℂ)) l)

theorem flight_frame_restore_read (c : Constants) {l : ℝ} (hl : 2 ≤ l)
    (u : amplitudeSpace) (a : Component) {v : FourierLp}
    (hv : ⇑v =ᵐ[volume] fun k => frameRep u.val k a) :
    let y := flightFrameRestore c l u
    let B := Real.sqrt c.hbar / Real.sqrt 2
    let q := (B/l : ℝ) • flightFrameQ l (v + flightFrameJ v)
    let p := (B*l : ℝ) • (-Complex.I • flightFrameP l (v - flightFrameJ v))
    (⇑(flightFrameSpatialRead q) =ᵐ[volume] position y a) ∧
    (⇑(flightFrameSpatialRead p) =ᵐ[volume] velocity y a) ∧
    ∀ j, ⇑(flightFrameSpatialRead ((l:ℂ)^2 • flightFrameBandD l j q)) =ᵐ[volume]
      partialD (position y a) j := by
  intro y B q p
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hQ : (fun k => (y k a + realMate y k a) / (Real.sqrt 2 * ‖k‖ : ℝ)) =ᵐ[volume] ⇑q :=
    (flight_frame_restore_spectra c hl u a hv).1
  have hP : (fun k => -Complex.I * (y k a - realMate y k a) / Real.sqrt 2) =ᵐ[volume] ⇑p :=
    (flight_frame_restore_spectra c hl u a hv).2
  have hYZero (k : Space3) (hk : k ∉ S) : y k a = 0 := by
    change (Real.sqrt (c.hbar * ‖k‖) • S.indicator (frameRep u.val) k) a = 0
    simp only [indicator_of_notMem hk, smul_zero, Pi.zero_apply]
  have hMateZero (k : Space3) (hk : k ∉ S) : realMate y k a = 0 := by
    have hNeg : -k ∉ S := by simpa only [S, mem_ofPred_eq, norm_neg] using hk
    change conj (y (-k) a) = 0
    rw [hYZero (-k) hNeg, map_zero]
  have hQZero : ∀ᵐ k ∂volume, k ∉ S → q k = 0 := by
    filter_upwards [hQ] with k hq hk
    change (y k a + realMate y k a) / (Real.sqrt 2 * ‖k‖ : ℝ) = q k at hq
    simpa only [hYZero k hk, hMateZero k hk, add_zero, zero_div] using hq.symm
  have hPZero : ∀ᵐ k ∂volume, k ∉ S → p k = 0 := by
    filter_upwards [hP] with k hp hk
    change -Complex.I * (y k a - realMate y k a) / Real.sqrt 2 = p k at hp
    simpa only [hYZero k hk, hMateZero k hk, sub_zero, mul_zero, zero_div] using hp.symm
  have hUpper (k : Space3) (hk : l^4 < ‖k‖) : k ∉ S := fun h => (not_le_of_gt hk) h.2
  have hR : 0 < l^4 := pow_pos (by linarith) 4
  obtain ⟨hQInt, _, hQDerivative⟩ := flight_frame_strong_scalar (v := q) hR
    (hQZero.mono fun k hk h => hk (hUpper k h))
  obtain ⟨hPInt, _, _⟩ := flight_frame_strong_scalar (v := p) hR
    (hPZero.mono fun k hk h => hk (hUpper k h))
  have hPosition : inverseReal q = position y a := (radial_inverseReal_congr hQ).symm
  have hVelocity : inverseReal p = velocity y a := (radial_inverseReal_congr hP).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← hPosition]
    exact flight_frame_spatial_read hQInt .rfl
  · rw [← hVelocity]
    exact flight_frame_spatial_read hPInt .rfl
  · intro j
    have hBand : flightFrameBandCut l q = q := by
      apply Lp.ext
      filter_upwards [flight_frame_band_cut hl q, hQZero] with k hcut hz
      change flightFrameBandCut l q k = S.indicator (⇑q) k at hcut
      rw [hcut]
      by_cases hk : k ∈ S
      · rw [indicator_of_mem hk]
      · rw [indicator_of_notMem hk, hz hk]
    have hWeight := flight_frame_band_D hl j q
    rw [hBand] at hWeight
    obtain ⟨hjInt, hjDerivative⟩ := hQDerivative j
    have hRead := flight_frame_spatial_read hjInt hWeight.symm
    rw [← hjDerivative, hPosition] at hRead
    exact hRead

end QG.Scalar.Fields
