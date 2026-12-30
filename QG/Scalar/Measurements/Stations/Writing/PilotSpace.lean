import QG.Scalar.Measurements.Stations.Recovery.PilotPlanRecords

/-! Cubic space for the records and every occupied prefix, including refusals. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.Stations (frequency gridScale levels prefixRecord)
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- A zero padded coordinate is also an enabled outcome index. -/
theorem pilot_records_subset (T : PilotPlan w P N L C) :
    T.records ⊆ enabledPilotRecords N T.K := by
  intro r hr
  rw [mem_enabledPilotRecords]
  intro i
  have he := ((T.limits.2.2 i r).2.2).1
  rw [← he]
  have h := (T.all r).mp hr i
  split at h
  · exact h
  · rw [h]
    exact (T.arms i r).levels_positive

private theorem pilot_levels_le (T : PilotPlan w P N L C) (hN : 1 ≤ (N:ℝ))
    (hC : 1 ≤ C) (i : Fin 6) :
    (levels N i (T.K i) : ℝ) ≤ C * (N:ℝ)^4 := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have lower := ((T.limits.2.2 i 0).2.2).2.1
  by_cases hi : i.val < 2
  · rw [frequency,ite_eq_left hi] at lower
    have h₀ : 1 ≤ (N:ℝ)^(25/24:ℝ) :=
      Real.one_le_rpow hN (by norm_num)
    have hK := (div_le_div_of_nonneg_right h₀ hc.le).trans lower
    have hk : 0 < T.K i := (one_div_pos.mpr hc).trans_le hK
    have hz : gridScale N ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
    rw [levels,ite_eq_left hi]
    refine (Nat.floor_le (div_nonneg
      (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hk.le)).trans ?_
    rw [div_le_iff₀ hk, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz.trans (by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp hK)) (by positivity)
  · rw [levels,ite_eq_right hi]
    refine (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans ?_
    have ht : (N:ℝ)^(7/4:ℝ) ≤ (N:ℝ)^4 := by
      exact (Real.rpow_le_rpow_of_exponent_le hN
        (by norm_num : (7/4:ℝ) ≤ ((4:ℕ):ℝ))).trans_eq (Real.rpow_natCast _ _)
    exact ht.trans (le_mul_of_one_le_left (by positivity) hC)

private theorem log2_pilot_bound (hn : 1 ≤ (N:ℝ)) (hC : 1 ≤ C)
    {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ (C * (N:ℝ)^4)^7) :
    log2 y ≤ 70*C*N := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  rcases hy.eq_or_lt with h|h
  · rw [← h,log2,Real.log_zero,zero_div]
    positivity
  have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [log2,div_le_iff₀ (by linarith : 0 < Real.log 2)]
  refine (Real.log_le_log h hu).trans ?_
  rw [Real.log_pow,Real.log_mul hc.ne' (by positivity),Real.log_pow]
  push_cast
  calc
    _ ≤ 7*(C + 4*N) := by
      gcongr <;> exact Real.log_le_self (by positivity)
    _ ≤ 35*C*N := by
      linarith [mul_le_mul_of_nonneg_left hn hc.le,
        mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg N (α := ℝ))]
    _ = 70*C*N*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

/-- Uniform in the physical scale, all prior choices, all prefix
permissions and all arms meeting the literal window inequalities. -/
theorem pilot_spaces_linear (T : PilotPlan w P N L C) (hN : 1 ≤ N) (hC : 1 ≤ C) :
    log2 T.records.card ≤ 70*C*N ∧ pilotSpace T (70*C*N) := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  let R := C*(N:ℝ)^4
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hn)
  have hlev := pilot_levels_le T hn hC
  have hcard : (T.records.card : ℝ) ≤ R^6 := by
    have h := Finset.card_le_card (pilot_records_subset T)
    rw [card_enabledPilotRecords] at h
    calc
      _ ≤ ((∏ i, levels N i (T.K i) : ℕ) : ℝ) := by exact_mod_cast h
      _ = ∏ i, (levels N i (T.K i) : ℝ) := Nat.cast_prod _ _
      _ ≤ ∏ _i : Fin 6, R :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hlev i)
      _ = _ := by simp
  constructor
  · exact log2_pilot_bound hn hC (Nat.cast_nonneg _)
      (hcard.trans (pow_le_pow_right₀ hr (by decide : 6 ≤ 7)))
  intro i
  apply log2_pilot_bound hn hC (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  let s := T.records.image (fun r => prefixRecord r i)
  calc
    _ ≤ ∑ _r ∈ s, R := by
      apply Finset.sum_le_sum
      intro r _
      rw [((T.limits.2.2 i r).2.2).1]
      exact hlev i
    _ = (s.card:ℝ) * R := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ R^6 * R := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr Finset.card_image_le).trans hcard) (zero_le_one.trans hr)
    _ = _ := (pow_succ R 6).symm

theorem pilot_spaces (T : PilotPlan w P N L C) (hN : 9 ≤ N) (hC : 1 ≤ C) :
    log2 T.records.card ≤ C*(N:ℝ)^3 ∧ pilotSpace T (C*(N:ℝ)^3) := by
  have h₉ : 9 ≤ (N:ℝ) := by exact_mod_cast hN
  have hs : (70:ℝ) ≤ (N:ℝ)^2 := by nlinarith
  have hu : 70*C*N ≤ C*(N:ℝ)^3 := by
    have h : 0 ≤ C := zero_le_one.trans hC
    linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C * N)]
  obtain ⟨hR,hP⟩ := pilot_spaces_linear T (by omega) hC
  exact ⟨hR.trans hu, fun i => (hP i).trans hu⟩

end QG.Scalar.Measurements.Stations
