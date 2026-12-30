import QG.Scalar.Fields.Flight.Grazing.FlightFrameLow
import QG.Scalar.Fields.Flight.Grazing.FlightFrameHigh
import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

/-! Extract the energy Hessian from its velocity on a packet.
Symmetry handles the infrared output before division by frequency. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private annulus_indicator_valid annulus_indicator_contracts from
  QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem flight_frame_split (c : Constants) {C r R : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hR : r^2 ≤ R)
    {T : Amp → Amp}
    (hT : ∀ f, X 2 f → X 2 (T f) ∧ xNorm 2 (T f) ≤ C * xNorm 2 f)
    (hs : ∀ v w, X 2 v → X 2 w → (pairAmp (T v) w).re = (pairAmp (T w) v).re)
    {a u v w z : Amp} (ha : X 2 a) (hu : Amplitude u) (hv : Amplitude v) (hw : Amplitude w)
    (hz : Amplitude z) (he : Amplitude (toEnergy c u)) (hf : Amplitude (vectorField w))
    (hEq : toEnergy c v =ᵐ[volume] vectorField z)
    (hBand : ∀ k : Space3, ‖k‖ < R → a k = 0 ∧ z k = 0) :
    normAmp (T a - z) ≤ C * ((1+(r^2)^2)/R^2) * normAmp a + normAmp (T a - w) +
      (normAmp (toEnergy c u - vectorField w) / r^2 + Real.sqrt c.hbar / r * normAmp (u - v)) := by
  let L : Set Space3 := {k | ‖k‖ < r^2}
  let H : Set Space3 := {k | r^2 ≤ ‖k‖}
  have hH : MeasurableSet H := measurableSet_le measurable_const measurable_norm
  obtain ⟨hl,hLow⟩ := flight_frame_low (r := r^2) hC ((sq_pos_of_pos hr).trans_le hR) hT hs ha
    (fun k hk => (hBand k hk).1)
  obtain ⟨hh,hHigh⟩ := flight_frame_high c hr hu hv hw hz he hf hEq
  have hAmp := amplitude_sub (amplitude_norm_of_X (hT a ha).1).1 hw
  have hMid := annulus_indicator_valid hH hAmp
  have hParts : T a - z = L.indicator (T a) + H.indicator (T a - w) + H.indicator (w - z) := by
    funext k
    rcases lt_or_ge ‖k‖ (r^2) with h|h
    · have h₁ : k ∈ L := h
      have h₂ : k ∉ H := not_le.mpr h
      simp only [Pi.add_apply, Pi.sub_apply, indicator_of_mem h₁, indicator_of_notMem h₂,
        (hBand k (h.trans_le hR)).2, sub_zero, add_zero]
    · have h₁ : k ∉ L := not_lt.mpr h
      have h₂ : k ∈ H := h
      simp only [Pi.add_apply, Pi.sub_apply, indicator_of_notMem h₁, indicator_of_mem h₂,
        zero_add, sub_add_sub_cancel]
  have hSum {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      normAmp (f+g) ≤ normAmp f + normAmp g := by
    rw [← ampLp_norm (amplitude_add hf hg), ampLp_add hf hg, ← ampLp_norm hf, ← ampLp_norm hg]
    exact norm_add_le _ _
  rw [hParts]
  exact (hSum (amplitude_add hl hMid) hh).trans (add_le_add
    ((hSum hl hMid).trans (add_le_add hLow (annulus_indicator_contracts hH hAmp))) hHigh)

end QG.Scalar.Fields
