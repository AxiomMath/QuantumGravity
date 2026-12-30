import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighWeight
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighInverse
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
import QG.Scalar.Fields.Flight.Screen.FlightFrameAxis

/-! Uniform weighted estimates for the inverse images of the two incident probes. -/

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.Scalar.Fields QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

open private frame_inverse_apply from QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => Param × ℝ
local notation "Mat" => Matrix Component Component ℂ

theorem stationWardFrameBall {n : ℕ} {I K : Set (Time)}
    {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
    {P : Fin n → Time → Space3 → Space3 → Mat}
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hp : FlightFrameCoefficient I p)
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i)) :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ ∀ {θ : Param}, (θ,(0:ℝ)) ∈ K →
      ∀ {b R : ℝ} {T : Tangent}, FlightFrameAt b R (pilotGrazingLogOp (p (θ,0)))
        ((pilotGrazingCorrections g θ).map fun f => f 0) T →
      ∀ {s : ℝ}, 2 ≤ s → ∀ {a : Space3}, ‖a‖ = 1 →
      ∀ {z : Amp}, Amplitude z → normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
      ∀ u ∈ ({z, Complex.I • z} : Set Amp), ∀ j,
        X j (T.inverse u) ∧ xNorm j (T.inverse u) ≤ C j * (1+s^2)^j := by
  choose D hD hInverse using fun j => flight_frame_time_high_inverse hI hK hKI hp hg j
  choose A hA hInput hOutput using flight_frame_time_high_weight
  refine ⟨fun j => max 1 (A j * D j * A j), fun _ => le_max_left _ _, ?_⟩
  intro θ hθ b R T frame s hs a ha z hz hn hSupport u hu j
  have huAmp : Amplitude u := by
    have he : u = z ∨ u = Complex.I • z := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hu
    rcases he with rfl | rfl
    · exact hz
    · exact amplitude_smul Complex.I hz
  obtain ⟨hv, hApply⟩ := (frame.2.2 huAmp).2
  have hUndo : amplitudePoint hv =
      flightFrameTimeUndo p (pilotGrazingCorrections g) θ 0 (amplitudePoint huAmp) := by
    rw [flightFrameTimeUndo, frame_inverse_apply]
    exact hApply
  obtain ⟨hw, hwNorm⟩ := hInput j hs ha hz hn hSupport u hu
  obtain ⟨hvw, hvwNorm⟩ := hInverse j (θ,0) hθ huAmp hv hUndo hw
  obtain ⟨hvX, hvNorm⟩ := hOutput j hvw
  have hA₀ : 0 ≤ A j := zero_le_one.trans (hA j)
  let w := fun k => flightFrameOffset 2 0 k ^ j
  refine ⟨hvX, ?_⟩
  calc
    xNorm j (T.inverse u) ≤ A j * (D j * normAmp (weightedAmp u w)) :=
      hvNorm.trans (mul_le_mul_of_nonneg_left hvwNorm hA₀)
    _ ≤ A j * (D j * (A j * (1+s^2)^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwNorm (hD j)) hA₀
    _ = (A j * D j * A j) * (1+s^2)^j := by ring
    _ ≤ max 1 (A j * D j * A j) * (1+s^2)^j :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end QG.Scalar.Measurements.Stations
