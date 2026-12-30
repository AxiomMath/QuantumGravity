import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

/-! Read a real-linear energy operator on the exact amplitude representatives. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry
open QG.Scalar.Geometry.DifferenceProof (amplitudeReal real_smul_amp)

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationCutPoint {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    amplitudePoint hu = amplitudePoint hv ↔ u =ᵐ[volume] v := by
  constructor
  · intro h
    have he : ampLp u = ampLp v := congrArg Subtype.val h
    have hr := frameRep_ampLp hv
    rw [← he] at hr
    exact (frameRep_ampLp hu).symm.trans hr
  · exact fun h => Subtype.ext (ampLp_congr hu hv h)

private theorem cutPoint_real_add (a : ℝ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ∃ h : Amplitude (a • f + g), amplitudePoint h = a • amplitudePoint hf + amplitudePoint hg := by
  refine ⟨amplitude_add (amplitudeReal a hf) hg, Subtype.ext ?_⟩
  change ampLp (a • f + g) = a • ampLp f + ampLp g
  rw [ampLp_add (amplitudeReal a hf) hg, real_smul_amp, ampLp_smul _ hf, Complex.coe_smul]
  rfl

theorem stationCutOperator (T : amplitudeSpace →L[ℝ] amplitudeSpace) {K : ℝ}
    (hT : ∀ v, ‖T v‖ ≤ K * ‖v‖) :
    ∃ A : Amp → Amp, BoundedReal A ∧ (∀ f, Amplitude f → normAmp (A f) ≤ K * normAmp f) ∧
      ∀ f (hf : Amplitude f), A f = frameRep (T (amplitudePoint hf)).val := by
  classical
  let A : Amp → Amp := fun f => if hf : Amplitude f then frameRep (T (amplitudePoint hf)).val else 0
  have hA (f : Amp) (hf : Amplitude f) : A f = frameRep (T (amplitudePoint hf)).val := by
    simp only [A, dite_eq_left hf]
  have hRep (f : Amp) (hf : Amplitude f) :
      ∃ h : Amplitude (A f), amplitudePoint h = T (amplitudePoint hf) := by
    rw [hA f hf]
    exact Fields.flight_frame_rep _
  have hBound (f : Amp) (hf : Amplitude f) : normAmp (A f) ≤ K * normAmp f := by
    obtain ⟨hv, hv'⟩ := hRep f hf
    rw [← ampLp_norm hv, ← ampLp_norm hf]
    change ‖amplitudePoint hv‖ ≤ K * ‖amplitudePoint hf‖
    rw [hv']
    exact hT _
  refine ⟨A, ⟨K, ?_⟩, hBound, hA⟩
  intro f hf
  obtain ⟨hAf, heAf⟩ := hRep f hf
  refine ⟨hAf, hBound f hf, ?_⟩
  intro g hg a
  obtain ⟨hAg, heAg⟩ := hRep g hg
  obtain ⟨hin, hin'⟩ := cutPoint_real_add a hf hg
  obtain ⟨hout, hout'⟩ := cutPoint_real_add a hAf hAg
  obtain ⟨hAin, hAin'⟩ := hRep _ hin
  apply (stationCutPoint hAin hout).mp
  rw [hAin', hout', hin', heAf, heAg, map_add, map_smul]

end QG.Scalar.Measurements.Stations
