import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighInverse
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighWeight
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! The station frame inverse preserves each weighted amplitude space. -/

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

open Dirichlet (amplitude_norm_of_order)
open private frame_inverse_apply from QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => Param × ℝ
local notation "Mat" => Matrix Component Component ℂ

theorem stationWardFrameInverse {n : ℕ} {I : Set (Time)}
    {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
    {P : Fin n → Time → Space3 → Space3 → Mat}
    (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i))
    {θ : Param} (hθ : (θ,(0:ℝ)) ∈ I)
    {b R : ℝ} {T : Tangent}
    (frame : FlightFrameAt b R (pilotGrazingLogOp (p (θ,0)))
      ((pilotGrazingCorrections g θ).map fun f => f 0) T) :
    ∀ j : ℕ, ∃ D ≥ (0:ℝ), ∀ {f : Amp}, X j f →
      X j (T.inverse f) ∧ xNorm j (T.inverse f) ≤ D * xNorm j f := by
  intro j
  obtain ⟨C, hC, hInverse⟩ := flight_frame_time_high_inverse hI
    isCompact_singleton (singleton_subset_iff.mpr hθ) hp hg j
  obtain ⟨D, hD, _, hOutput⟩ := flight_frame_time_high_weight j
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  let v := flightFrameOffset 2 0
  have hv (k : Space3) : v k = 1 + (2 : ℝ)⁻¹ * ‖k‖ := by
    simp only [v, flightFrameOffset, smul_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by norm_num : (0:ℝ) ≤ 2))]
  have hv₀ (k : Space3) : 0 ≤ v k := by rw [hv]; positivity
  have hvMeas : Measurable v := by
    change Measurable (fun k => v k)
    simp_rw [hv]
    fun_prop
  have hvLe (k : Space3) : v k ≤ 2 * bracket k := by
    have hOne : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hNorm : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
    rw [hv]
    linarith only [hOne, hNorm, norm_nonneg k]
  have hWeight (k : Space3) : |v k ^ j| ≤ (2:ℝ)^j * bracket k ^ j := by
    rw [abs_of_nonneg (pow_nonneg (hv₀ k) _), ← mul_pow]
    exact pow_le_pow_left₀ (hv₀ k) (hvLe k) j
  refine ⟨D * C * (2:ℝ)^j, by positivity, ?_⟩
  intro f hfX
  have hf := (amplitude_norm_of_order hfX).1
  obtain ⟨hw, hwNorm⟩ := weighted_amplitude_of_X hfX (hvMeas.pow_const j) hWeight
  obtain ⟨hh, hApply⟩ := (frame.2.2 hf).2
  have hUndo : amplitudePoint hh =
      flightFrameTimeUndo p (pilotGrazingCorrections g) θ 0 (amplitudePoint hf) := by
    rw [flightFrameTimeUndo, frame_inverse_apply]
    exact hApply
  obtain ⟨hhw, hhwNorm⟩ := hInverse (θ,0) (mem_singleton _) hf hh hUndo hw
  obtain ⟨hhX, hhNorm⟩ := hOutput hhw
  refine ⟨hhX, ?_⟩
  calc
    xNorm j (T.inverse f) ≤ D * (C * normAmp (weightedAmp f fun k => v k ^ j)) :=
      hhNorm.trans (mul_le_mul_of_nonneg_left hhwNorm hD₀)
    _ ≤ D * (C * ((2:ℝ)^j * xNorm j f)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwNorm hC) hD₀
    _ = D * C * (2:ℝ)^j * xNorm j f := by ring

end QG.Scalar.Measurements.Stations
