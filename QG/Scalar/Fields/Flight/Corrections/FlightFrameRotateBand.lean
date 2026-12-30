import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateSlots
import QG.Scalar.Fields.Flight.Corrections.FlightFrameNormalized

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFillingGateCovariance
open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Split" => Bool → Block
local notation "S" => flightFrameScreenOp

theorem flight_frame_normalized_band (c : Constants) (z : Space3 → ValueCoordinates × (RateIndex → ℝ))
    (H : Space3 → DensityValues) (m : ℕ) {l : ℝ} (hl : 2 ≤ l) (u : Slots) (i : Component) :
    let v := flightFrameRealAct (flightFrameNormalized c z H m l) u
    flightFrameBandCut l (v i) = v i := by
  let C := flightFrameBandCut l
  have hDynamic (R : Bool → Bool → Block)
      (hBand : ∀ b (w : Slots) (j : Component),
        C (flightFrameAct (R false b) w j) = flightFrameAct (R false b) w j) :
      C (flightFrameRealAct (flightFrameDynamic R) u i) =
        flightFrameRealAct (flightFrameDynamic R) u i := by
    have hClosed (b : Bool) (w : Slots) :
        C (flightFrameAct (flightFrameDynamic R b) w i) =
          flightFrameAct (flightFrameDynamic R b) w i := by
      let y := flightFrameAct (R false b) (flightFrameAct S w)
      have hy : (fun j => C (y j)) = y := funext (hBand b (flightFrameAct S w))
      have hScreen : C (flightFrameAct S y i) = flightFrameAct S y i := by
        rw [← (flight_frame_screen_op_commute hl y i).2.2, hy]
      have hAction : flightFrameAct (flightFrameDynamic R b) w =
          (-Complex.I / 2) • flightFrameAct S y := by
        simp only [flightFrameDynamic, flight_frame_act_smul, flight_frame_act_mul, y]
      rw [hAction, Pi.smul_apply, map_smul, hScreen]
    change C (flightFrameAct (flightFrameDynamic R false) u i +
        flightFrameAct (flightFrameDynamic R true) (fun j => flightFrameJ (u j)) i) =
      flightFrameAct (flightFrameDynamic R false) u i +
        flightFrameAct (flightFrameDynamic R true) (fun j => flightFrameJ (u j)) i
    rw [map_add, hClosed, hClosed]
  intro v
  exact hDynamic (fun a b => flightFrameReduced c z H m a b l)
    (fun b w j => flight_frame_reduced_band c z H m false b hl w j)

theorem flight_frame_rotate_band (O : Rot) {l : ℝ} (hl : 2 ≤ l) {v : Slots}
    (hv : ∀ i, flightFrameBandCut l (v i) = v i) (i : Component) :
    flightFrameBandCut l (flightFrameRotateSlots O v i) = flightFrameRotateSlots O v i := by
  let band : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hPull (k : Space3) : O.symm k ∈ band ↔ k ∈ band := by
    change (1 ≤ ‖O.symm k‖ ∧ ‖O.symm k‖ ≤ l^4) ↔ (1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4)
    rw [O.symm.norm_map]
  have hComm (w : FourierLp) : flightFrameBandCut l (flightFrameRotateLp O w) =
      flightFrameRotateLp O (flightFrameBandCut l w) := by
    apply Lp.ext
    have hBack := O.symm.measurePreserving.quasiMeasurePreserving.ae (flight_frame_band_cut hl w)
    filter_upwards [flight_frame_band_cut hl (flightFrameRotateLp O w),
      flight_frame_rotate_lp O (flightFrameBandCut l w), flight_frame_rotate_lp O w, hBack]
      with k hCut hRotCut hRot hBack
    change flightFrameBandCut l (flightFrameRotateLp O w) k =
      band.indicator (⇑(flightFrameRotateLp O w)) k at hCut
    change flightFrameBandCut l w (O.symm k) = band.indicator (⇑w) (O.symm k) at hBack
    rw [hCut, hRotCut, hBack]
    by_cases hk : k ∈ band
    · rw [indicator_of_mem hk, indicator_of_mem ((hPull k).mpr hk), hRot]
    · rw [indicator_of_notMem hk, indicator_of_notMem (mt (hPull k).mp hk)]
  simp only [flightFrameRotateSlots, map_sum, map_smul, hComm, hv]

theorem FlightFrameHamiltonian.input {R : Split} (h : FlightFrameHamiltonian R) {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (u : Slots) : flightFrameRealAct R (U (V u)) = flightFrameRealAct R u := by
  have hRight (b : Bool) : R b * S = R b := by
    calc
      _ = (S * R b * S) * S := congrArg (· * S) (h.1 b).symm
      _ = _ := by rw [Matrix.mul_assoc, flight_frame_screen_op_exact.2.2, h.1 b]
  rw [← flight_frame_screen_op hU hV u]
  let J (w : Slots) : Slots := fun j => flightFrameJ (w j)
  have hFlip : J (flightFrameAct S u) = flightFrameAct S (J u) :=
    (flight_frame_screen_flip u).symm
  change flightFrameAct (R false) (flightFrameAct S u) +
      flightFrameAct (R true) (J (flightFrameAct S u)) =
    flightFrameAct (R false) u + flightFrameAct (R true) (J u)
  rw [hFlip, ← flight_frame_act_mul, ← flight_frame_act_mul, hRight, hRight]

end QG.Scalar.Fields
