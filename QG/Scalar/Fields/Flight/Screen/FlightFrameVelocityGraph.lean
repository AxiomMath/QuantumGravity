import QG.Scalar.Fields.Flight.Screen.FlightFrameCutGraph
import QG.Scalar.Fields.Flight.Screen.FlightFrameVelocity

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_velocity_graph (c : Constants) {R : ℝ} (hR : 1 ≤ R) :
    ∃ K ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {a : ℂ}, ‖a‖ = 1 →
    ∀ {m A : amplitudeSpace}, ‖m‖ ≤ R → ‖A‖ ≤ R*l^2 →
    ∀ {P B : FrameOp}, ‖P‖ ≤ R → ‖B‖ ≤ R →
    ∀ {T : Tangent} {z : Amp},
    (∃ h : Amplitude (T.inverse (a • z)), amplitudePoint h = P (a • m)) →
    let v := flightFrameSeed c T l (a • z)
    let W := flightFrameVelocity c l P B a m A
    SmoothEnergy v ∧ SmoothEnergy W ∧ xNorm 4 W + xNorm 4 v ≤ K*l^20 := by
  let C := 16 * Real.sqrt c.hbar
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hR₀ := zero_le_one.trans hR
  refine ⟨1 + 3 * C * R^2, le_add_of_nonneg_right (by positivity), ?_⟩
  intro l hl a ha m A hm hA P B hP hB T z hInv v W
  have hl₀ := zero_le_one.trans hl
  have hl₂ : 1 ≤ l^2 := one_le_pow₀ hl
  have hm' : ‖a • m‖ ≤ R := by
    rwa [norm_smul, ha, one_mul]
  have hA' : ‖a • (-Complex.I • A)‖ ≤ R*l^2 := by
    rwa [norm_smul, norm_smul, ha, norm_neg, Complex.norm_I, one_mul, one_mul]
  have hApply (Q : FrameOp) (hQ : ‖Q‖ ≤ R) (x : amplitudeSpace) : ‖Q x‖ ≤ R * ‖x‖ :=
    (Q.le_opNorm x).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg x))
  obtain ⟨hInverse, hPoint⟩ := hInv
  have hInverseNorm : normAmp (T.inverse (a • z)) ≤ R^2 := by
    rw [← ampLp_norm hInverse]
    change ‖amplitudePoint hInverse‖ ≤ R^2
    rw [hPoint, pow_two]
    exact (hApply P hP _).trans (mul_le_mul_of_nonneg_left hm' hR₀)
  let U := B (a • m) + P (a • (-Complex.I • A))
  have hU : ‖U‖ ≤ R^2 + R^2*l^2 := by
    calc
      _ ≤ ‖B (a • m)‖ + ‖P (a • (-Complex.I • A))‖ := norm_add_le _ _
      _ ≤ R * R + R * (R * l^2) := add_le_add
        ((hApply B hB _).trans (mul_le_mul_of_nonneg_left hm' hR₀))
        ((hApply P hP _).trans (mul_le_mul_of_nonneg_left hA' hR₀))
      _ = _ := by ring
  obtain ⟨hRep, hRepPoint⟩ := flight_frame_rep U
  have hRepNorm : normAmp (frameRep U.val) = ‖U‖ := by
    rw [← ampLp_norm hRep]
    change ‖amplitudePoint hRep‖ = ‖U‖
    rw [hRepPoint]
  have hGraphV : xNorm 4 v ≤ C*l^18*R^2 :=
    (flight_frame_cut_graph c hl hInverse).trans
      (mul_le_mul_of_nonneg_left hInverseNorm (by positivity))
  have hGraphW : xNorm 4 W ≤ C*l^18*(R^2 + R^2*l^2) :=
    (flight_frame_cut_graph c hl hRep).trans
      (mul_le_mul_of_nonneg_left (hRepNorm.trans_le hU) (by positivity))
  obtain ⟨hSmooth, _⟩ := flight_frame_plane c hl
  refine ⟨(hSmooth hInverse).1, (hSmooth hRep).1, ?_⟩
  calc
    _ ≤ C*l^18*(R^2 + R^2*l^2) + C*l^18*R^2 := add_le_add hGraphW hGraphV
    _ = (C*l^18*R^2)*(2+l^2) := by ring
    _ ≤ (C*l^18*R^2)*(3*l^2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hl₂]) (by positivity)
    _ = (3*C*R^2)*l^20 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end QG.Scalar.Fields
