import QG.Scalar.Measurements.Stations.Ward.StationWardFrameBall
import QG.Scalar.Measurements.Stations.Ward.StationWardApproxLabel

/-! Paired label approximations with uniform energy bounds for the actual inverse frame. -/

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.Scalar.Fields QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

open private frame_inverse_apply from QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
open private frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => Param × ℝ
local notation "Mat" => Matrix Component Component ℂ

set_option maxHeartbeats 1000000 in
theorem stationWardLabelPair (c : Constants) {n : ℕ} {I K : Set (Time)}
    {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
    {P : Fin n → Time → Space3 → Space3 → Mat}
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hp : FlightFrameCoefficient I p)
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i)) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ ∀ {θ : Param}, (θ,(0:ℝ)) ∈ K →
      ∀ {b R : ℝ} {T : Tangent}, FlightFrameAt b R (pilotGrazingLogOp (p (θ,0)))
        ((pilotGrazingCorrections g θ).map fun f => f 0) T →
      ∀ {s : ℝ}, 2 ≤ s → ∀ {a : Space3}, ‖a‖ = 1 →
      ∀ {z : Amp} (hz : Amplitude z), normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
      let y := amplitudePoint hz
      ∀ j J : ℕ, ∀ η > (0:ℝ), ∃ w u : Label,
        Annular (amplitude c.hbar w) ∧ Annular (amplitude c.hbar u) ∧
        xNorm j (amplitude c.hbar w - T.inverse z) ≤ η ∧
        xNorm j (amplitude c.hbar u - T.inverse (Complex.I • z)) ≤ η ∧
        ‖amplitudePoint (amplitude_valid c.quantum w) - W θ 0 y‖ ≤ η ∧
        ‖amplitudePoint (amplitude_valid c.quantum u) - W θ 0 (Complex.I • y)‖ ≤ η ∧
        xNorm J (energyData c w) ≤ C J * (1+s^2)^(J+1) ∧
        xNorm J (energyData c u) ≤ C J * (1+s^2)^(J+1) := by
  intro W
  obtain ⟨B, hB, hBall⟩ := stationWardFrameBall hI hK hKI hp hg
  let C (J : ℕ) := 1 + Real.sqrt c.hbar * B (J+1)
  have hSqrt : 0 ≤ Real.sqrt c.hbar := Real.sqrt_nonneg _
  refine ⟨C, fun J => le_add_of_nonneg_right (mul_nonneg hSqrt (zero_le_one.trans (hB (J+1)))), ?_⟩
  intro θ hθ b R T frame s hs a ha z hz hn hSupport y j J η hη
  have hIncident := hBall hθ frame hs ha hz hn hSupport
  have hPow : 1 ≤ (1+s^2)^(J+1) :=
    one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg s))
  have hApprox {v : Amp} (hv : Amplitude v) (hMem : v ∈ ({z, Complex.I • z} : Set Amp)) :
      ∃ w : Label, Annular (amplitude c.hbar w) ∧
        xNorm j (amplitude c.hbar w - T.inverse v) ≤ η ∧
        ‖amplitudePoint (amplitude_valid c.quantum w) - W θ 0 (amplitudePoint hv)‖ ≤ η ∧
        xNorm J (energyData c w) ≤ C J * (1+s^2)^(J+1) := by
    have hSmooth : SmoothEnergy (T.inverse v) := fun k => (hIncident v hMem k).1
    obtain ⟨w, hw, hWeighted, hNorm, hEnergy⟩ := stationWardApproxLabel c hSmooth j J hη
    obtain ⟨hvInv, hApply⟩ := (frame.2.2 hv).2
    have hUndo : amplitudePoint hvInv = W θ 0 (amplitudePoint hv) := by
      change amplitudePoint hvInv =
        flightFrameTimeUndo p (pilotGrazingCorrections g) θ 0 (amplitudePoint hv)
      rw [flightFrameTimeUndo, frame_inverse_apply]
      exact hApply
    have hDistance :
        ‖amplitudePoint (amplitude_valid c.quantum w) - W θ 0 (amplitudePoint hv)‖ ≤ η := by
      rw [← hUndo]
      change ‖ampLp (amplitude c.hbar w) - ampLp (T.inverse v)‖ ≤ η
      rw [← ampLp_sub hw.1 hvInv, ampLp_norm (amplitude_sub hw.1 hvInv)]
      exact hNorm
    refine ⟨w, hw, hWeighted, hDistance, hEnergy.trans ?_⟩
    calc
      1 + Real.sqrt c.hbar * xNorm (J+1) (T.inverse v) ≤
          (1+s^2)^(J+1) + Real.sqrt c.hbar * (B (J+1) * (1+s^2)^(J+1)) :=
        add_le_add hPow (mul_le_mul_of_nonneg_left (hIncident v hMem (J+1)).2 hSqrt)
      _ = C J * (1+s^2)^(J+1) := by unfold C; ring
  obtain ⟨w, hw, hwX, hwPoint, hwEnergy⟩ := hApprox hz (by simp)
  obtain ⟨u, hu, huX, huPoint, huEnergy⟩ := hApprox (amplitude_smul Complex.I hz) (by simp)
  have hPhase : Complex.I • y = amplitudePoint (amplitude_smul Complex.I hz) :=
    (frame_point_smul Complex.I hz).symm
  refine ⟨w, u, hw, hu, hwX, huX, hwPoint, ?_, hwEnergy, huEnergy⟩
  rw [hPhase]
  exact huPoint

end QG.Scalar.Measurements.Stations
