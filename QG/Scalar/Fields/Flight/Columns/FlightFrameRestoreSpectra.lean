import QG.Scalar.Fields.Flight.Columns.FlightFrameCutPower
import QG.Scalar.Fields.Flight.Time.FlightFrameRestore
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip
import QG.Scalar.Fields.Flight.Columns.FlightFrameAngularSymbol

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

theorem flight_frame_restore_spectra (c : Constants) {l : ℝ} (hl : 2 ≤ l)
    (u : amplitudeSpace) (a : Component) {v : FourierLp}
    (hv : ⇑v =ᵐ[volume] fun k => frameRep u.val k a) :
    let y := flightFrameRestore c l u
    let H := fun k : Space3 => (Real.sqrt ‖k‖ : ℂ)
    let Q := flightFrameMomentumOp (flightFrameCutMultiplier (fun k => (H k)⁻¹) l)
    let P := flightFrameMomentumOp (flightFrameCutMultiplier H l)
    let B := Real.sqrt c.hbar / Real.sqrt 2
    (fun k => (y k a + realMate y k a) / (Real.sqrt 2 * ‖k‖ : ℝ)) =ᵐ[volume]
      ⇑((B/l : ℝ) • Q (v + flightFrameJ v)) ∧
    (fun k => -Complex.I * (y k a - realMate y k a) / Real.sqrt 2) =ᵐ[volume]
      ⇑((B*l : ℝ) • (-Complex.I • P (v - flightFrameJ v))) := by
  intro y H Q P B
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  let W (k : Space3) : ℂ := (Real.sqrt c.hbar * Real.sqrt ‖k‖ : ℝ)
  let w := flightFrameJ v
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ) < 2).trans_le hl
  obtain ⟨hH, hHom, hInv, hInvHom⟩ := flight_frame_half_power
  obtain ⟨_, _, hPBound⟩ := flight_frame_cut_power hH hHom (by norm_num)
  obtain ⟨_, _, hQBound⟩ := flight_frame_cut_power hInv hInvHom (by norm_num)
  have hQRep : ⇑(Q (v + w)) =ᵐ[volume]
      fun k => flightFrameCutMultiplier (fun z => (H z)⁻¹) l k * (v + w) k :=
    (flight_frame_momentum_op (hQBound l hl).1 (hQBound l hl).2.1).2 (v + w)
  have hPRep : ⇑(P (v - w)) =ᵐ[volume] fun k => flightFrameCutMultiplier H l k * (v - w) k :=
    (flight_frame_momentum_op (hPBound l hl).1 (hPBound l hl).2.1).2 (v - w)
  have hQ : ⇑((B/l : ℝ) • Q (v + w)) =ᵐ[volume]
      fun k => ((B/l : ℝ) : ℂ) * (flightFrameCutMultiplier (fun z => (H z)⁻¹) l k * (v k + w k)) := by
    filter_upwards [Lp.coeFn_smul (B/l) (Q (v + w)), hQRep, Lp.coeFn_add v w] with k hs hq ha
    simp only [hs, Pi.smul_apply, hq, ha, Pi.add_apply, Complex.real_smul]
  have hP : ⇑((B*l : ℝ) • (-Complex.I • P (v - w))) =ᵐ[volume]
      fun k => ((B*l : ℝ) : ℂ) * (-Complex.I * (flightFrameCutMultiplier H l k * (v k - w k))) := by
    filter_upwards [Lp.coeFn_smul (B*l) (-Complex.I • P (v - w)),
      Lp.coeFn_smul (-Complex.I) (P (v - w)), hPRep, Lp.coeFn_sub v w] with k hs hi hp hs'
    simp only [hs, Pi.smul_apply, hi, hp, hs', Pi.sub_apply, Complex.real_smul, smul_eq_mul]
  have hRestore (k : Space3) : y k a = if k ∈ S then W k * frameRep u.val k a else 0 := by
    change (Real.sqrt (c.hbar * ‖k‖) • S.indicator (frameRep u.val) k) a = _
    by_cases hk : k ∈ S
    · simp only [indicator_of_mem hk, Pi.smul_apply, Complex.real_smul,
        Real.sqrt_mul c.quantum.le, ite_eq_left hk, W]
    · simp only [indicator_of_notMem hk, smul_zero, Pi.zero_apply, ite_eq_right hk]
  have hY : (fun k => y k a) =ᵐ[volume] fun k => if k ∈ S then W k * v k else 0 := by
    filter_upwards [hv] with k hk
    change v k = frameRep u.val k a at hk
    rw [hRestore, ← hk]
  have hEven (k : Space3) : -k ∈ S ↔ k ∈ S := by
    change (1 ≤ ‖-k‖ ∧ ‖-k‖ ≤ l^4) ↔ (1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4)
    simp only [norm_neg]
  have hMate : (fun k => realMate y k a) =ᵐ[volume] fun k => if k ∈ S then W k * w k else 0 := by
    have hMeasure := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
    filter_upwards [hMeasure.ae hY, flight_frame_J.1.1 v] with k hy hj
    change y (-k) a = (if -k ∈ S then W (-k) * v (-k) else 0) at hy
    change w k = conj (v (-k)) at hj
    rw [realMate, hy]
    by_cases hk : k ∈ S
    · simp only [ite_eq_left ((hEven k).mpr hk), ite_eq_left hk, W, norm_neg, map_mul,
        Complex.conj_ofReal, hj]
    · have hn : -k ∉ S := fun he => hk ((hEven k).mp he)
      simp only [ite_eq_right hn, ite_eq_right hk, map_zero]
  have hScale (k : Space3) : H ((l^2)⁻¹ • k) = H k / l := by
    change (↑(Real.sqrt ‖(l^2)⁻¹ • k‖) : ℂ) = (↑(Real.sqrt ‖k‖) : ℂ) / ↑l
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_inv, Real.sqrt_sq hl₀.le, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv,
      mul_comm]
  have hSpectra : ∀ᵐ k ∂(volume : Measure Space3),
      (y k a + realMate y k a) / (Real.sqrt 2 * ‖k‖ : ℝ) = ((B/l : ℝ) • Q (v + w)) k ∧
      -Complex.I * (y k a - realMate y k a) / Real.sqrt 2 =
        ((B*l : ℝ) • (-Complex.I • P (v - w))) k := by
    filter_upwards [hY, hMate, hQ, hP] with k hy hm hq hp
    change y k a = _ at hy
    change realMate y k a = _ at hm
    rw [hy, hm, hq, hp]
    by_cases hk : k ∈ S
    · have hPCut : flightFrameCutMultiplier H l k = H k / l := by
        rw [flightFrameCutMultiplier, indicator_of_mem hk, hScale]
      have hQCut : flightFrameCutMultiplier (fun z => (H z)⁻¹) l k = (l : ℂ) * (H k)⁻¹ := by
        rw [flightFrameCutMultiplier, indicator_of_mem hk, hScale, inv_div, div_eq_mul_inv]
      have hPosReal : Real.sqrt c.hbar * Real.sqrt ‖k‖ / (Real.sqrt 2 * ‖k‖) =
          (B/l) * (l * (Real.sqrt ‖k‖)⁻¹) := by
        rw [mul_div_mul_comm, Real.sqrt_div_self]
        change B * (Real.sqrt ‖k‖)⁻¹ = _
        rw [← mul_assoc, div_mul_cancel₀ B hl₀.ne']
      have hVelReal : Real.sqrt c.hbar * Real.sqrt ‖k‖ / Real.sqrt 2 =
          (B*l) * (Real.sqrt ‖k‖ / l) := by
        calc
          _ = B * Real.sqrt ‖k‖ := by unfold B; ring
          _ = _ := by field_simp [hl₀.ne']
      have hPos : W k / (Real.sqrt 2 * ‖k‖ : ℝ) =
          ((B/l : ℝ) : ℂ) * ((l : ℂ) * (H k)⁻¹) := by
        simpa only [W, H, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv] using
          congrArg Complex.ofReal hPosReal
      have hVel : W k / Real.sqrt 2 = ((B*l : ℝ) : ℂ) * (H k / l) := by
        simpa only [W, H, Complex.ofReal_div, Complex.ofReal_mul] using
          congrArg Complex.ofReal hVelReal
      simp only [ite_eq_left hk, hPCut, hQCut]
      constructor
      · calc
          _ = (W k / (Real.sqrt 2 * ‖k‖ : ℝ)) * (v k + w k) := by ring
          _ = _ := by rw [hPos]; ring
      · calc
          _ = -Complex.I * (W k / Real.sqrt 2) * (v k - w k) := by ring
          _ = _ := by rw [hVel]; ring
    · have hCutZero (A : Space3 → ℂ) : flightFrameCutMultiplier A l k = 0 := by
        rw [flightFrameCutMultiplier, indicator_of_notMem hk]
      simp [hk, hCutZero]
  exact ⟨hSpectra.mono fun _ hk => hk.1, hSpectra.mono fun _ hk => hk.2⟩

end QG.Scalar.Fields
