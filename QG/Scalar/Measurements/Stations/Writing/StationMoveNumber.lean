import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGraph
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCountBound

/-! Interpolate the move estimate from the original number graph to the first count moment. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical.CompactModes
open QG.Scalar.Evaporation.TerminalQuadraticGraph (numberCut)
open QG.Scalar.Evaporation.TerminalCompactControl (symm_sub_norm)
open private numberCut_sector from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGraph
open private number_sector_norm_sq_hasSum from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCountBound

set_option autoImplicit false

def StationNumberBound {c : Constants} (x : Realized c) (v : x.H.E) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ s : Finset ℕ, (∑ n ∈ s, (1 + (n:ℝ)) * ‖x.F.number.P {(n:ℝ)} v‖^2) ≤ K^2

private theorem stationNumberCut_graph {c : Constants} (x : Realized c) (m : ℕ)
    {v : x.H.E} {K : ℝ} (hv : StationNumberBound x v K) :
    ∃ G ≤ (1 + (m : ℝ)) * K, numberGraph x (numberCut x m v) G := by
  let weight (n : ℕ) := (1 + (n : ℝ)) ^ 3 * ‖x.F.number.P {(n : ℝ)} (numberCut x m v)‖ ^ 2
  let s := Finset.range (m + 1)
  let Q := ∑ n ∈ s, weight n
  have hK := hv.1
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun n _ => by
    dsimp [weight]
    positivity
  have hZero (n : ℕ) (hn : n ∉ s) : weight n = 0 := by
    have hnm : ¬ n ≤ m := fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [weight, numberCut_sector, hnm]
  have hBound : Q ≤ (1 + (m : ℝ)) ^ 2 * K ^ 2 := calc
    Q ≤ ∑ n ∈ s, (1 + (m : ℝ)) ^ 2 * ((1 + (n : ℝ)) * ‖x.F.number.P {(n : ℝ)} v‖ ^ 2) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      dsimp only [weight]
      rw [numberCut_sector, ite_eq_left hnm]
      calc
        _ = (1 + (n : ℝ)) ^ 2 * ((1 + (n : ℝ)) * ‖x.F.number.P {(n : ℝ)} v‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hnm') 2) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hv.2 s) (sq_nonneg _)
  refine ⟨Real.sqrt Q, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩, Real.sqrt_nonneg _, ?_⟩
  · simpa only [mul_pow] using hBound
  · rw [Real.sq_sqrt hQ]
    exact hasSum_sum_of_ne_finset_zero hZero

private theorem stationNumberCut_tail {c : Constants} (x : Realized c) (m : ℕ)
    {v : x.H.E} {K ε : ℝ} (hv : StationNumberBound x v K) (hε : 0 ≤ ε)
    (hThreshold : 1 ≤ ε ^ 2 * (1 + (m : ℝ))) :
    ‖v - numberCut x m v‖ ≤ ε * K := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hε hv.1) ?_
  rw [mul_pow]
  refine le_of_tendsto' (number_sector_norm_sq_hasSum (v - numberCut x m v)) fun s => ?_
  calc
    _ ≤ ∑ n ∈ s, ε ^ 2 * ((1 + (n : ℝ)) * ‖x.F.number.P {(n : ℝ)} v‖ ^ 2) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [map_sub, numberCut_sector]
      by_cases hnm : n ≤ m
      · rw [ite_eq_left hnm, sub_self, norm_zero, zero_pow two_ne_zero]
        positivity
      · rw [ite_eq_right hnm, sub_zero, ← mul_assoc]
        have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge hnm))
        have hWeight := hThreshold.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl hmn) (sq_nonneg ε))
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hWeight (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hv.2 s) (sq_nonneg ε)

theorem stationMoveNumber {c : Constants} (x : Realized c) (U : Unitary x.H x.H)
    {ε : ℝ} (hε : 0 < ε) (hOne : ε ≤ 1)
    (hGraph : ∀ v G, numberGraph x v G → ‖U v - v‖ ≤ ε^3*G)
    (v : x.H.E) {K : ℝ} (hv : StationNumberBound x v K) :
    ‖U v - v‖ ≤ 4*ε*K ∧ ‖U.symm v - v‖ ≤ 4*ε*K := by
  let m := ⌊(ε ^ 2)⁻¹⌋₊
  let w := numberCut x m v
  have hmLow : (ε ^ 2)⁻¹ ≤ 1 + (m : ℝ) := by
    simpa only [m, add_comm] using (Nat.lt_floor_add_one ((ε ^ 2)⁻¹)).le
  have hmHigh : (m : ℝ) ≤ (ε ^ 2)⁻¹ := Nat.floor_le (by positivity)
  have hInv : ε ^ 2 * (ε ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hε.ne')
  have hThreshold : 1 ≤ ε ^ 2 * (1 + (m : ℝ)) := calc
    1 = ε ^ 2 * (ε ^ 2)⁻¹ := hInv.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hmLow (sq_nonneg ε)
  have hTail : ‖v - w‖ ≤ ε * K := stationNumberCut_tail x m hv hε.le hThreshold
  obtain ⟨G, hG, hCut⟩ := stationNumberCut_graph x m hv
  have hScale : ε ^ 3 * (1 + (m : ℝ)) ≤ 2 * ε := calc
    _ ≤ ε ^ 3 * (1 + (ε ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hmHigh) (pow_nonneg hε.le _)
    _ = ε * (ε ^ 2 + ε ^ 2 * (ε ^ 2)⁻¹) := by ring
    _ = ε * (ε ^ 2 + 1) := by rw [hInv]
    _ ≤ 2 * ε := by
      rw [mul_comm 2 ε]
      have hp : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hOne
      exact mul_le_mul_of_nonneg_left (by linarith only [hp]) hε.le
  have hMove : ‖U w - w‖ ≤ 2 * ε * K := calc
    _ ≤ ε ^ 3 * G := hGraph _ _ hCut
    _ ≤ ε ^ 3 * ((1 + (m : ℝ)) * K) := mul_le_mul_of_nonneg_left hG (pow_nonneg hε.le _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hScale hv.1
  have hForward : ‖U v - v‖ ≤ 4*ε*K := calc
    _ ≤ ‖U v - U w‖ + ‖U w - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖U v - U w‖ + (‖U w - w‖ + ‖w - v‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = ‖v - w‖ + (‖U w - w‖ + ‖v - w‖) := by
      rw [← map_sub, U.norm_map, norm_sub_rev w v]
    _ ≤ ε * K + (2 * ε * K + ε * K) := add_le_add hTail (add_le_add hMove hTail)
    _ = _ := by ring
  exact ⟨hForward, (symm_sub_norm U v).le.trans hForward⟩

end QG.Scalar.Measurements.Stations
