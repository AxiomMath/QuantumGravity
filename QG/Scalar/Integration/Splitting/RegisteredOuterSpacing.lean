import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageSchedule

/-! The actual upper-trial stages differ by at most one on the outer comparison windows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredOuterSpacing

open Canonical.RadialDelay

set_option autoImplicit false

private abbrev onset (d : ℕ → ℕ) (n : ℕ) : ℝ := (2 : ℝ) ^ d n

variable (W : Windows) (d : ℕ → ℕ)
variable (hscale : ∀ n, 4 ≤ onset d n)
variable (hsep : ∀ n, onset d n ^ (n + 5) ≤ onset d (n + 1))
variable (hindex : ∀ n r, r ∈ Ico (onset d n) (onset d (n + 1)) → W.stage r = n + 3)

include hscale hsep in
private theorem onset_lt_next (n : ℕ) : onset d n < onset d (n + 1) :=
  (lt_self_pow₀ (by linarith [hscale n] : 1 < onset d n) (by omega : 1 < n + 5)).trans_le (hsep n)

include hscale hsep hindex in
private theorem stage_onset (n : ℕ) : W.stage (onset d n) = n + 3 :=
  hindex n (onset d n) ⟨le_rfl, onset_lt_next d hscale hsep n⟩

include hscale hsep hindex in
private theorem exists_stage_interval {B : ℝ} (hB : onset d 0 ≤ B) :
    ∃ n, B ∈ Ico (onset d n) (onset d (n + 1)) := by
  have hLater : ∃ n, B < onset d (n + 1) := by
    refine ⟨W.stage B, lt_of_not_ge ?_⟩
    intro h
    have h := W.increasing h
    rw [stage_onset W d hscale hsep hindex] at h
    omega
  refine ⟨Nat.find hLater, ?_, Nat.find_spec hLater⟩
  cases h : Nat.find hLater with
  | zero => exact hB
  | succ n =>
    by_contra! hLt
    have hMin := Nat.find_min' hLater hLt
    omega

include hscale hsep hindex in
/-- Beyond a fixed onset, the power window lies between the preceding onset
and the end of the following stage. Endpoints of the power window are included. -/
theorem eventually_stage_close_pow :
    ∀ᶠ B : ℝ in atTop, ∀ t ∈ Icc (B ^ (2 / 3 : ℝ)) (B ^ (20 : ℕ)),
      W.stage t ≤ W.stage B + 1 ∧ W.stage B ≤ W.stage t + 1 := by
  have hOnsetMono : Monotone (onset d) :=
    monotone_nat_of_le_succ fun n => (onset_lt_next d hscale hsep n).le
  filter_upwards [eventually_ge_atTop (onset d 14)] with B hTail
  have hB₀ := (hOnsetMono (Nat.zero_le 14)).trans hTail
  obtain ⟨n, hBand⟩ := exists_stage_interval W d hscale hsep hindex hB₀
  have hStage := hindex n B hBand
  have hn : 14 ≤ n := by
    have h := W.increasing hTail
    rw [stage_onset W d hscale hsep hindex, hStage] at h
    omega
  have hBpos : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 4).trans ((hscale 0).trans hB₀)
  have hNext₁ : 1 ≤ onset d (n + 1) := (by norm_num : (1 : ℝ) ≤ 4).trans (hscale (n + 1))
  have hUpper : B ^ (20 : ℕ) < onset d (n + 2) := by
    calc
      B ^ (20 : ℕ) < onset d (n + 1) ^ (20 : ℕ) := pow_lt_pow_left₀ hBand.2 hBpos (by decide)
      _ ≤ onset d (n + 1) ^ (n + 1 + 5) := pow_le_pow_right₀ hNext₁ (by omega)
      _ ≤ onset d (n + 2) := hsep (n + 1)
  have hPrev₁ : 1 ≤ onset d (n - 1) := (by norm_num : (1 : ℝ) ≤ 4).trans (hscale (n - 1))
  have hPrevPow : onset d (n - 1) ^ (2 : ℕ) ≤ B := by
    have hSep := hsep (n - 1)
    rw [show n - 1 + 1 = n by omega] at hSep
    exact (pow_le_pow_right₀ hPrev₁ (by omega : 2 ≤ n - 1 + 5)).trans (hSep.trans hBand.1)
  have hLower : onset d (n - 1) ≤ B ^ (2 / 3 : ℝ) := by
    calc
      onset d (n - 1) = onset d (n - 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ onset d (n - 1) ^ (2 * (2 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hPrev₁ (by norm_num)
      _ = (onset d (n - 1) ^ (2 : ℕ)) ^ (2 / 3 : ℝ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul
          (zero_le_one.trans hPrev₁) 2 (2 / 3 : ℝ)
      _ ≤ B ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hPrevPow (by norm_num)
  intro t ht
  have hLeft := W.increasing (hLower.trans ht.1)
  rw [stage_onset W d hscale hsep hindex] at hLeft
  have hRight : W.stage t ≤ W.stage B + 1 := by
    by_cases h : t ≤ onset d (n + 1)
    · have h := W.increasing h
      rw [stage_onset W d hscale hsep hindex] at h
      omega
    · have h := hindex (n + 1) t ⟨le_of_not_ge h, ht.2.trans_lt hUpper⟩
      omega
  exact ⟨hRight, by omega⟩

private theorem linear_window_subset {B : ℝ} (hB : (128 : ℝ) ^ (3 : ℕ) ≤ B) :
    Icc (B / 128) (16 * B) ⊆ Icc (B ^ (2 / 3 : ℝ)) (B ^ (20 : ℕ)) := by
  have hB₁₆ : 16 ≤ B := (show (16 : ℝ) ≤ (128 : ℝ) ^ (3 : ℕ) by norm_num).trans hB
  have hPos : 0 < B := by linarith
  have hRoot : 128 ≤ B ^ (1 / 3 : ℝ) := by
    calc
      (128 : ℝ) = ((128 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 128) 3]
        norm_num
      _ ≤ B ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hB (by norm_num)
  have hLow : B ^ (2 / 3 : ℝ) ≤ B / 128 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 128)).2
    calc
      B ^ (2 / 3 : ℝ) * 128 ≤ B ^ (2 / 3 : ℝ) * B ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hRoot (by positivity)
      _ = B := by rw [← Real.rpow_add hPos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hHigh : 16 * B ≤ B ^ (20 : ℕ) := by
    calc
      16 * B ≤ B * B := mul_le_mul_of_nonneg_right hB₁₆ hPos.le
      _ = B ^ (2 : ℕ) := (pow_two B).symm
      _ ≤ B ^ (20 : ℕ) := pow_le_pow_right₀ (by linarith) (by decide)
  intro t ht
  exact ⟨hLow.trans ht.1, ht.2.trans hHigh⟩

include hscale hsep hindex in
/-- Both comparison windows obey the same one-stage estimate on a common tail. -/
theorem eventually_stage_close_windows :
    ∀ᶠ B : ℝ in atTop,
      (∀ t ∈ Icc (B ^ (2 / 3 : ℝ)) (B ^ (20 : ℕ)),
        W.stage t ≤ W.stage B + 1 ∧ W.stage B ≤ W.stage t + 1) ∧
      (∀ t ∈ Icc (B / 128) (16 * B),
        W.stage t ≤ W.stage B + 1 ∧ W.stage B ≤ W.stage t + 1) := by
  filter_upwards [eventually_stage_close_pow W d hscale hsep hindex,
    eventually_ge_atTop ((128 : ℝ) ^ (3 : ℕ))] with B hPow hB
  exact ⟨hPow, fun t ht => hPow t (linear_window_subset hB ht)⟩

include hscale hsep hindex in
theorem eventually_stage_close_linear :
    ∀ᶠ B : ℝ in atTop, ∀ t ∈ Icc (B / 128) (16 * B),
      W.stage t ≤ W.stage B + 1 ∧ W.stage B ≤ W.stage t + 1 :=
  (eventually_stage_close_windows W d hscale hsep hindex).mono fun _ h => h.2

include hscale hsep hindex in
/-- For the lower comparison alone, monotonicity removes the upper endpoint. -/
theorem eventually_stage_le_add_one :
    ∀ᶠ B : ℝ in atTop, ∀ t ≥ B / 128, W.stage B ≤ W.stage t + 1 := by
  filter_upwards [eventually_stage_close_linear W d hscale hsep hindex,
    eventually_ge_atTop (0 : ℝ)] with B hClose hB
  intro t ht
  exact (hClose (B / 128) ⟨le_rfl, by linarith⟩).2.trans
    (Nat.add_le_add_right (W.increasing ht) 1)

end QG.Scalar.Integration.RegisteredOuterSpacing
