import QG.Scalar.Measurements.Stations.Pulses.StationPredictionGeometry
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram

/-! Preserve the writer's angular band under return to the equatorial frame. -/

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations
open private bandApproximation from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram
open private prefixNorm_add from QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb

set_option autoImplicit false

/-- An amplitude perturbation changes the error bound with the same band
and the same approximation coefficients. -/
theorem stationAngularTail_change {H : Harmonics} {A : StationSources.Annulus}
    {ε η τ : ℝ} {f g : Amp} (h : StationSources.angularTail H ε A f)
    (hg : Amplitude g) (hf : Amplitude f) (he : normAmp (g-f) ≤ η) (ht : ε+η ≤ τ) :
    StationSources.angularTail H τ A g := by
  obtain ⟨coeff, hApprox, hDiff, hError⟩ := h
  let approx : Amp := bandApproximation H A coeff
  change Amplitude approx at hApprox
  change Amplitude (f - approx) at hDiff
  change normAmp (f - approx) ≤ ε at hError
  refine ⟨coeff, ?_⟩
  change Amplitude approx ∧ Amplitude (g - approx) ∧ normAmp (g - approx) ≤ τ
  refine ⟨hApprox, amplitude_sub hg hApprox, ?_⟩
  calc
    normAmp (g - approx) = normAmp ((f - approx) + (g - f)) := congrArg normAmp (by abel)
    _ ≤ normAmp (f - approx) + normAmp (g - f) := prefixNorm_add hDiff (amplitude_sub hg hf)
    _ ≤ ε + η := add_le_add hError he
    _ ≤ τ := ht

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box}

/-- Both returned writer axes inherit the angular band when the ideal tail
and the inverse-transported correction fit within the declared budget. -/
theorem stationWriterDataTail (W : Writer w S P A E θ L C) (hL : 0 < L)
    {B ε η : ℝ} (hB : 0 ≤ B)
    (hInv : ∀ f, Amplitude f →
      normAmp ((S [(P.z θ.val,2*W.σ)]).inverse f) ≤ B * normAmp f)
    (hErr : ∀ i (s : Bool), StationSources.axisError b L ε
      (if s then W.T.p i else W.T.q i) (W.ideal (i,s)))
    (band : StationSources.Annulus)
    (hTail : ∀ i s, StationSources.angularTail H η band
      ((P.right θ.val θ.property).f (A.sample θ i s)))
    (hBudget : η + B*ε ≤ W.approximationError) (i : k.Ports) :
    let G := (S [(P.z θ.val,2*W.σ)]).inverse
    StationSources.angularTail H W.approximationError band (G (dilate L⁻¹ (W.T.q i))) ∧
      StationSources.angularTail H W.approximationError band (G (dilate L⁻¹ (W.T.p i))) := by
  intro G
  let U := S [(P.z θ.val,2*W.σ)]
  obtain ⟨_, hInverse⟩ := U.continuous.2
  have hAxis (s : Bool) :
      StationSources.angularTail H W.approximationError band
        (G (dilate L⁻¹ (StationFlags.axis W.T (i,s)))) := by
    let u := (P.right θ.val θ.property).f (A.sample θ i s)
    have hu : Amplitude u := ((P.right θ.val θ.property).norm _ (A.shape θ i s).1.1).1
    have ha : Amplitude (StationFlags.axis W.T (i,s)) := stationAxis_valid W.T.skew _
    have hg : Amplitude (G (dilate L⁻¹ (StationFlags.axis W.T (i,s)))) :=
      (hInverse _ (dilate_valid (inv_pos.mpr hL) ha)).1
    have hAxisError := hErr i s
    rw [W.central i s] at hAxisError
    have hReturned := stationReturnedAxis_error U hL hB hInv ha hu hAxisError
    exact stationAngularTail_change (hTail i s) hg hu hReturned hBudget
  exact ⟨hAxis false, hAxis true⟩


end QG.Scalar.Measurements.Stations
