import QG.Scalar.Measurements.Stations.Rays.StationJoinedForm
import QG.Scalar.Measurements.Stations.Rays.StationJoinedCompact
import QG.Scalar.Measurements.Stations.Rays.StationJoinedInverse
import QG.Scalar.Measurements.Stations.Rays.StationJoinedDual
import QG.Scalar.Measurements.Stations.Rays.StationCutRestriction

/-! Construct both energy operators from smooth data and compact CCR. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry Fields QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 100000

variable {c : Constants} {b d M : ℝ} {hb : 0 < b} {hd : 0 < d}
    {a : Bool} {S : Finset ModeIndex} {P : Finset StationPolarIndex}


local notation "Cut" => StationCutJoined hb a S P

/-- Physical estimates on one finite set of modes. X is the equatorial
restriction on annular incident data. A compact test lies in a single
slot on one side of the rim. The dual estimate needs only smooth pairs
which meet with constant position and zero momentum near the rim. -/
def StationCutBounds (c : Constants) (M : ℝ) (X : Amp → Cut) : Prop :=
  (∀ f, Annular f → ‖X f‖ ≤ M * normAmp (toEnergy c f)) ∧
  (∀ f, Annular f → ∀ z : Cut, StationJoinedPlateau z →
    |stationJoinedForm (X (toEnergy c f)) z| ≤ 2*M * ‖z‖ * normAmp f) ∧
  ∃ u : Cut → Amp,
    (∀ z, StationJoinedTest z → Amplitude (u z)) ∧
    (∀ z, StationJoinedTest z → ∀ f, Annular f →
      stationJoinedForm (X f) z = -2 * (pairAmp f (u z)).im) ∧
    ∀ z, StationJoinedTest z → z.val.2 = 0 →
      ∀ w, StationJoinedTest w → -2 * (pairAmp (u z) (u w)).im = stationJoinedForm z w

/-- The compact readings define the restriction uniquely. Its skew
transpose produces the bounded synthesis with the same price. -/
theorem StationCutBounds.operators {X : Amp → Cut} (h : StationCutBounds c M X) (hM : 0 ≤ M) :
    ∃ (R : amplitudeSpace →L[ℝ] Cut) (E : Cut →L[ℝ] amplitudeSpace),
      (∀ v, ‖R v‖ ≤ M * ‖v‖) ∧ (∀ z, ‖E z‖ ≤ M * ‖z‖) ∧
      (∀ z, ∀ f, Annular f → stationJoinedForm (X f) z =
        -2 * (pairAmp f (toAmp c (frameRep (E z).val))).im) ∧
      (∀ z, ∀ f (hf : Annular f), stationJoinedForm (R (amplitudePoint hf.1)) z =
        -2 * (pairAmp (toAmp c f) (toAmp c (frameRep (E z).val))).im) ∧
      ∀ z : Cut, z.val.2 = 0 → R (E z) = z := by
  obtain ⟨hX,hDual,u,hu,hRead,hCCR⟩ := h
  let A : NormedAddCommGroup (Cut) := inferInstance
  let U : NormedSpace ℝ (Cut) := Submodule.normedSpace (stationCutCollar hb a S P)
  let I : CompleteSpace (Cut) := stationJoinedComplete hb a S P
  obtain ⟨R,hR,hRX⟩ :=
    @stationCutRestriction (Cut) A U I c (stationJoinedLinear hb a S P) StationJoinedTest
      (fun h => stationJoinedRecover h) X M hM hX
      (fun w hw => ⟨u w,hu w hw,hRead w hw⟩)
  have price (f : Amp) (hf : Annular f) (z : Cut) :
      |stationJoinedForm (R (amplitudePoint (stationAnnularEnergy c
        (stationAnnularEnergy c hf)).1)) z| ≤ 2*M * ‖z‖ * normAmp f := by
    rw [hRX _ (stationAnnularEnergy c hf)]
    exact stationJoinedDual (hDual f hf) z
  obtain ⟨E,hE,pair⟩ := @stationJoinedSynthesis (Cut) A U M c (stationJoinedLinear hb a S P) R hM price
  refine ⟨R,E,hR,hE,?_,?_,?_⟩
  · intro z f hf
    rw [← hRX f hf]
    exact pair z f hf
  · intro z f hf
    have he := pair z (toAmp c f) (stationAnnularAmp c hf)
    have hpt : amplitudePoint (stationAnnularEnergy c (stationAnnularAmp c hf)).1 =
        amplitudePoint hf.1 := by
      apply Subtype.ext
      exact congrArg ampLp (stationCutUndo c hf)
    rwa [hpt] at he
  · have cont (w : Cut) : Continuous (fun z => stationJoinedForm z w) := by
      exact (stationJoinedContinuous w).neg.congr (fun z => (stationJoinedSkew z w).symm)
    refine @stationJoinedInverse (Cut) A U c stationJoinedForm StationJoinedTest (fun z : Cut => z.val.2 = 0)
      cont (fun h => stationJoinedRecover h) (fun hz => stationJoinedCompact hz) R E pair u hu ?_ hCCR
    intro z hz f hf
    rw [hRX f hf]
    exact hRead z hz f hf

end QG.Scalar.Measurements.Stations
