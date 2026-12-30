import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatLowRadial
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWeightInverse

/-! A polynomial operator error on the moment kernel of the actual vacuum synthesis. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone
open private flatCore_data from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore

set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- All angular cutoffs and all energy cuts use the same constant.
The norm on the right is that of the original unweighted one-body column. -/
theorem stationFlatSum_low (c : Constants) {B : ℝ} (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (I : Band) {R : ℝ} {N : ℕ} {F : Profile}
      (s : Finset ModeIndex), 0 < R → 0 < N → smoothList F (Ioo 0 B) →
      (∀ (j : ModeIndex) (n : ℕ), n < N → (∫ r : ℝ, lowerAll j.degree (F j) r * r^n) = 0) →
      let u := stationFlatSum c I s F
      let v := weightAmp (fun k => stationFlatLow c.hbar R ‖k‖) u
      Amplitude v ∧ normAmp v ≤ D * (1+R)^6 / (N : ℝ)^5 * normAmp u := by
  obtain ⟨D,hD,hRadial⟩ := stationFlatLow_radial _ _ c.quantum hB
  refine ⟨D,hD,?_⟩
  intro I R N F s hR hN hF hMom u v
  have hData (j : ModeIndex) := flatCore_data hF j
  have hGram (j : ModeIndex) : GramData (F j) :=
    gramData_of_smooth_compact (hData j).1 (hData j).2.1
  have hZero (j : ModeIndex) (r : ℝ) (hr : r ≤ 0) : F j r = 0 :=
    Function.notMem_support.mp fun h => (not_lt_of_ge hr) ((hData j).2.2 (subset_closure h)).1
  have hAbove (j : ModeIndex) (r : ℝ) (hr : r > B) : F j r = 0 :=
    Function.notMem_support.mp fun h => (not_lt_of_ge hr.le) ((hData j).2.2 (subset_closure h)).2
  have hCost (j : ModeIndex) :=
    hRadial j.degree hR hN (hGram j) (hZero j) (hAbove j) (hMom j)
  obtain ⟨hValid,hSq⟩ := stationFlatSum_multiplier c I s (stationFlatLow c.hbar R)
    (stationFlatLow_measurable _ _) (fun j _ => hGram j) (fun j _ => (hCost j).1)
  refine ⟨hValid, le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))⟩
  unfold v u
  rw [hSq, mul_pow, stationFlatSum_norm c I s (fun j _ => (hData j).1)
    (fun j _ => (hData j).2.1), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (hCost j).2

end QG.Scalar.Measurements.Stations
