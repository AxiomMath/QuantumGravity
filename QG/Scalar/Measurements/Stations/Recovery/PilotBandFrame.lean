import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledBank
import QG.Scalar.Measurements.Stations.Readout.StationReturnFrame
import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLadder

/-! Ordinary amplitude bounds for the inverse-transported grazing frame. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission
open private stationReturnInverse_valid stationReturnInverse_pair
  from QG.Scalar.Measurements.Stations.Readout.StationReturnFrame

set_option autoImplicit false

/-- A single constant bounds the ordinary Lebesgue L² norms of the installed
axes, and inverse transport preserves their canonical skew pairing. -/
theorem pilotBandFrame {c : Constants} {x : Realized c} {w : Field x}
    (W : PilotGrazingInstalledCosts) :
    ∃ M ≥ (0 : ℝ), ∀ (E : BumpFrame w) {L K : ℝ}, 0 < L → 0 < K →
      (∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)) →
      GrazingTensorHigh E K W.high → GrazingTensorInfrared E K W.infrared →
      ∀ {B : ℝ} {U : Tangent}, Geometry.TangentBound B U →
        Shift (fun j => U.inverse (E.q K j)) (fun j => U.inverse (E.p K j)) ∧
        ∀ j, normAmp (U.inverse (E.q K j)) ≤ B * M ∧ normAmp (U.inverse (E.p K j)) ≤ B * M := by
  let D := (2 * ‖fieldScale c.hbar‖ * Real.sqrt c.hbar) * (Real.sqrt W.high + W.infrared)
  let M := D * Real.sqrt (1 / 2 : ℝ)
  have hM : 0 ≤ M := by
    have hIR := W.infrared_nonneg
    dsimp only [M, D]
    positivity
  refine ⟨M, hM, ?_⟩
  intro E L K hL hK axes high infrared B U hU
  let unit (j : Fin E.n) (s : Bool) (k : Fin E.n) (t : Bool) : ℝ :=
    if k = j ∧ t = s then 1 else 0
  have hUnitNorm (j : Fin E.n) (s : Bool) :
      ‖grazingQuadratureVector (unit j s)‖ = Real.sqrt (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg (grazingQuadratureVector (unit j s))),
      grazingQuadratureVector_norm_sq]
    cases s <;> simp [unit, ite_pow, Finset.sum_ite_eq']
  have hUnitBound (j : Fin E.n) (s : Bool) :
      normAmp (PilotSettings.synthesis (E.q K) (E.p K) (unit j s)) ≤ M := by
    have h := (grazingSynthesis_of_tensorBounds E hL hK W.high_nonneg W.infrared_nonneg
      axes high infrared (unit j s)).1
    simpa only [M, D, hUnitNorm] using h
  have hqBound (j : Fin E.n) : normAmp (E.q K j) ≤ M := by
    simpa [PilotSettings.synthesis, unit, ite_smul, Finset.sum_ite_eq'] using hUnitBound j false
  have hpBound (j : Fin E.n) : normAmp (E.p K j) ≤ M := by
    simpa [PilotSettings.synthesis, unit, ite_smul, Finset.sum_ite_eq'] using hUnitBound j true
  have hUndilate (a : Amp) : dilate L⁻¹ (dilate L a) = a := by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) a
  have hq (j : Fin E.n) : Amplitude (E.q K j) := by
    have h := dilate_valid (inv_pos.mpr hL) (E.frame.skew.1 j).1
    rwa [(axes j).1, hUndilate] at h
  have hp (j : Fin E.n) : Amplitude (E.p K j) := by
    have h := dilate_valid (inv_pos.mpr hL) (E.frame.skew.1 j).2
    rwa [(axes j).2, hUndilate] at h
  refine ⟨⟨fun j => ⟨stationReturnInverse_valid U (hq j), stationReturnInverse_valid U (hp j)⟩,
    fun i j => ?_⟩, fun j => ?_⟩
  · rw [stationReturnInverse_pair U (hq i) (hq j), stationReturnInverse_pair U (hp i) (hp j),
      stationReturnInverse_pair U (hq i) (hp j)]
    simpa only [(axes i).1, (axes j).1, (axes i).2, (axes j).2, dilate_pair hL]
      using E.frame.skew.2 i j
  · have hB : 0 ≤ B := zero_le_one.trans hU.1
    exact ⟨(hU.2 _ (hq j)).2.trans (mul_le_mul_of_nonneg_left (hqBound j) hB),
      (hU.2 _ (hp j)).2.trans (mul_le_mul_of_nonneg_left (hpBound j) hB)⟩

end QG.Scalar.Measurements.Stations
