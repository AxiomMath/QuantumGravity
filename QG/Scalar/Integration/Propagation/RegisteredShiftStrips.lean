import QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph

/-! Energy strips for the actual binding levels at the dyadic scale of
the source row. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredShift

open Set ScalarModel ScalarModel.BH Canonical.BindingRanges
open QG.Scalar.Binding QG.Scalar.Binding.BindingChainAssembly
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open private level_zero_of_head_zero from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private strip_zero_or_overlap overlap_bounds from QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletionGraph
open private first_read assigned_read from QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph

set_option autoImplicit false

/-- The dyad selected by the fourth-power row scale differs by at most a factor of two. -/
theorem scale_log_bounds {m : ℕ} (hm : 1 ≤ m) :
    r (Nat.log 2 (m^4)) ≤ scale m ∧ scale m ≤ 2 * r (Nat.log 2 (m^4)) := by
  have hpos : m^4 ≠ 0 := pow_ne_zero _ (Nat.ne_of_gt hm)
  have hlo := Nat.pow_log_le_self 2 hpos
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (m^4)
  unfold r scale
  refine ⟨by exact_mod_cast hlo, ?_⟩
  rw [mul_comm (2 : ℝ), ← pow_succ]
  exact_mod_cast hhi.le

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b} {n : ℕ}
  {G : FixedCompression.Inputs p x n} (A : Inputs G)

/-- A first successor reads on its kinetic strip whenever the source row is live. -/
theorem first_level_strip (m d : ℕ) (v : x.H.E) :
    A.first.level (d + 1) m v = 0 ∨
      (BindingVacancyBanks.firstVacancy x m d).reads (A.first.level (d + 1) m v) ∧
      stripWindow (BindingHeadSupport.firstStrip m) ⊆
        Icc (r (Nat.log 2 (m^4)) ^ (5 / 3 : ℝ)) (12 * r (Nat.log 2 (m^4)) ^ (5 / 3 : ℝ)) := by
  by_cases hm : floor n ≤ m
  · have hm1 : 1 ≤ m := (by decide : 1 ≤ 1024).trans ((le_max_left 1024 n).trans hm)
    let R := r (Nat.log 2 (m^4))
    obtain ⟨hlo, hhi⟩ := scale_log_bounds hm1
    have hR : 0 ≤ R := by dsimp [R, r]; positivity
    have hs : 1 ≤ scale m := one_le_pow₀ (by exact_mod_cast hm1)
    have hW : 1 ≤ scale m ^ (5 / 3 : ℝ) := Real.one_le_rpow hs (by norm_num)
    have hceil := Nat.ceil_lt_add_one (zero_le_one.trans hW)
    have htwo : (2 : ℝ) ^ (5 / 3 : ℝ) ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by rw [Real.rpow_two]; norm_num
    refine Or.inr ⟨first_read A m d v, ?_⟩
    intro E hE
    constructor
    · calc
        R ^ (5 / 3 : ℝ) ≤ scale m ^ (5 / 3 : ℝ) :=
          Real.rpow_le_rpow hR hlo (by norm_num)
        _ ≤ (BindingHeadSupport.firstStrip m : ℝ) := Nat.le_ceil _
        _ ≤ E := hE.1
    · calc
        E ≤ (BindingHeadSupport.firstStrip m : ℝ) + 1 := hE.2.le
        _ ≤ 3 * scale m ^ (5 / 3 : ℝ) := by
          unfold BindingHeadSupport.firstStrip
          linarith only [hceil, hW]
        _ ≤ 3 * (2 * R) ^ (5 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (zero_le_one.trans hs) hhi (by norm_num)) (by norm_num)
        _ ≤ 12 * R ^ (5 / 3 : ℝ) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith only [htwo]) (Real.rpow_nonneg hR _)
  · left
    have hz := (first_head A m).trans (BindingCopySupport.fixedRow_beforeFloor G (lt_of_not_ge hm))
    have hlevel : A.first.level (d + 1) m = 0 :=
      level_zero_of_head_zero (A.first.chain A.firstIntertwining) m hz (d + 1)
    rw [hlevel, zero_apply]

/-- A nonzero assigned level reads on a strip at the linear dyadic scale of its source row. -/
theorem assigned_level_strip (m i d : ℕ) (v : x.H.E) :
    A.assigned.level d (m, i) v = 0 ∨
      (BindingVacancyBanks.assignedVacancy x i m d).reads (A.assigned.level d (m, i) v) ∧
      stripWindow i ⊆ Icc (r (Nat.log 2 (m^4)) / 4) (10 * r (Nat.log 2 (m^4))) := by
  rcases strip_zero_or_overlap G m i with hz | ⟨hm, hoverlap⟩
  · left
    have hhead : A.assigned.level 0 (m, i) = 0 := by
      rw [assigned_head A, hz, mul_zero, zero_mul]
    have hlevel : A.assigned.level d (m, i) = 0 :=
      level_zero_of_head_zero (A.assigned.chain A.assignedIntertwining) (m, i) hhead d
    rw [hlevel, zero_apply]
  · have hm1024 : 1024 ≤ m := (le_max_left 1024 n).trans hm
    have hm1 : 1 ≤ m := (by decide : 1 ≤ 1024).trans hm1024
    obtain ⟨hmi, hiu, hil⟩ := overlap_bounds hm1024 hoverlap
    obtain ⟨hlo, hhi⟩ := scale_log_bounds hm1
    have hi1 : 1 ≤ (i : ℝ) := by exact_mod_cast hm1.trans hmi
    have hs : 1 ≤ scale m := one_le_pow₀ (by exact_mod_cast hm1)
    refine Or.inr ⟨assigned_read A m i d v, ?_⟩
    intro E hE
    exact ⟨(show r (Nat.log 2 (m^4)) / 4 ≤ (i : ℝ) by
      linarith only [hlo, hil, hi1]).trans hE.1,
      hE.2.le.trans (show (i : ℝ) + 1 ≤ 10 * r (Nat.log 2 (m^4)) by
        linarith only [hiu, hs, hhi])⟩

end QG.Scalar.Integration.RegisteredShift
