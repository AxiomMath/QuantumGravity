import QG.Scalar.Fields.Flight.Corrections.FlightFrameProfileJet
import QG.Scalar.Fields.Flight.Corrections.FlightFrameProfileScreen
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphCone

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

open private tt_scale plane_scaled_right from QG.Scalar.Fields.Flight.Corrections.FlightFramePlanePrincipal

theorem flight_frame_profile_pair (c : Constants) (H : DensityValues)
    (hψ : 0 < flightFrameRoot H) (hH : H.metric = (flightFrameRoot H)^4 • (1:Mat3))
    (A : DensityRates) {k : Space3} (hk : k ≠ 0) (s b : Bool) (i j : Component) :
    let u := flightFramePlaneProfile (flightFrameRoot H) k s (flightFrameScreenRow k i)
    let v := flightFramePlaneProfile (flightFrameRoot H) k b (flightFrameScreenRow k j)
    ((fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (H.coords,A.entry)
        (flightFrameJetSum c v) (flightFrameJetSum c u) : ℝ) : ℂ) =
      if s = b then 2 * (‖k‖:ℂ) * flightFrameCone H (flightFramePolarity b • k) *
        screenCoordinate j k i else 0 := by
  intro u v
  let ψ := flightFrameRoot H
  let q := flightFrameScreenRow k j
  let r := flightFrameScreenRow k i
  let Q := flightFrameTensor q
  let R := flightFrameTensor r
  have hQ : FlightFrameTT (fun a => k a) Q := flight_frame_profile_tt k j
  have hR : FlightFrameTT (fun a => k a) R := flight_frame_profile_tt k i
  have hInner : dot3 Q R + q sc * r sc = q i := by
    rw [dot3_comm Q R, mul_comm (q sc) (r sc)]
    exact flight_frame_profile_inner hk i j
  have hAuxZero (D : DensityRates) :
      (D.shiftBy (flightFramePlaneAux (fun a => k a) (0 : AuxiliarySlot → ℝ)) 1).entry = D.entry := by
    funext a
    rcases a with (⟨x,y,z⟩ | ⟨x,y⟩ | ⟨⟩ | x | x | ⟨x,y⟩) <;>
      simp [DensityRates.entry, DensityRates.shiftBy, flightFramePlaneAux, ratesOfJet]
  have hMode := flight_frame_plane_mode c H hψ hH A k hQ (tt_scale hQ (-flightFramePolarity b))
    hR.1 ((-flightFramePolarity s) • R) (q sc) (-flightFramePolarity b * q sc)
    (r sc) (-flightFramePolarity s * r sc) 0
  dsimp only at hMode
  rw [hAuxZero] at hMode
  simp only [dot3_scale, plane_scaled_right] at hMode
  have hValue :
      fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (H.coords,A.entry)
        (flightFrameJetSum c v) (flightFrameJetSum c u) =
      if s = b then 2 * ‖k‖ * ((1 + H.lapseCorrection) / ψ^2 * ‖k‖ -
        flightFramePolarity b * ∑ a, H.shift a * k a) * q i else 0 := by
    simp only [u, v, flight_frame_profile_jet]
    rw [hMode, ← hInner]
    cases s <;> cases b <;> simp [flightFramePolarity] <;> ring
  have hNorm : ‖flightFramePolarity b‖ = 1 := by
    cases b <;> norm_num [flightFramePolarity, Real.norm_eq_abs]
  have hShift : (∑ a, H.shift a * (flightFramePolarity b • k) a) =
      flightFramePolarity b * ∑ a, H.shift a * k a := by
    simp only [Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, mul_left_comm]
  have hCone : flightFrameCone H (flightFramePolarity b • k) =
      (((1 + H.lapseCorrection) / ψ^2 * ‖k‖ -
        flightFramePolarity b * ∑ a, H.shift a * k a : ℝ) : ℂ) := by
    rw [flightFrameCone, norm_smul, hNorm, one_mul, hShift]
  rw [hValue]
  by_cases hsb : s = b
  · simp only [hsb, ite_true, hCone, ← flight_frame_screen_row k j i, q, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  · simp only [hsb, ite_false, Complex.ofReal_zero]

theorem flight_frame_profile_constraint (c : Constants) (H : DensityValues)
    (hψ : 0 < flightFrameRoot H) (hH : H.metric = (flightFrameRoot H)^4 • (1:Mat3))
    (A : DensityRates) (k : Space3) (b : Bool) (j : Component) (a : AuxiliarySlot → ℝ) :
    let v := flightFramePlaneProfile (flightFrameRoot H) k b (flightFrameScreenRow k j)
    fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (H.coords,A.entry)
      (flightFrameJetSum c v) (flightFrameJetSum c (flightFrameAuxProfile k a)) = 0 := by
  intro v
  let ψ := flightFrameRoot H
  let q := flightFrameScreenRow k j
  let Q := flightFrameTensor q
  have hQ : FlightFrameTT (fun r => k r) Q := flight_frame_profile_tt k j
  have hZeroSymm : (0 : Mat3).IsSymm := Matrix.IsSymm.ext (fun _ _ => rfl)
  have hFreeZero :
      ((flightFramePlaneMode c ψ k 0 0 0 0).shiftBy (flightFramePlaneAux (fun r => k r) a) 1).entry =
        (flightFramePlaneAux (fun r => k r) a).entry := by
    funext r
    rcases r with (⟨x,y,z⟩ | ⟨x,y⟩ | ⟨⟩ | x | x | ⟨x,y⟩) <;>
      simp [DensityRates.entry, DensityRates.shiftBy, flightFramePlaneMode, flightFramePlaneFree]
  have hMode := flight_frame_plane_mode c H hψ hH A k hQ (tt_scale hQ (-flightFramePolarity b))
    hZeroSymm 0 (q sc) (-flightFramePolarity b * q sc) 0 0 a
  dsimp only at hMode
  rw [hFreeZero] at hMode
  simpa [v, flight_frame_profile_jet, flight_frame_profile_aux, dot3] using hMode

end QG.Scalar.Fields
