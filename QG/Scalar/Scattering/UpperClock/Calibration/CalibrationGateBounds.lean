import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGate
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount

/-! Uniform bounds and physical support of the particle calibration gate. -/

noncomputable section
open Set Filter
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Canonical.RadialDelay

theorem late_eventually (c : Constants) (W : Windows) : ∀ᶠ d in atTop, Late c W d := by
  have hp : Tendsto (fun d : ℕ => (2:ℝ)^d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hp.eventually W.slow, (W.unbounded.comp hp).eventually (eventually_ge_atTop 3),
    late_stage, eventually_ge_atTop 4, hp.eventually (eventually_gt_atTop (4*c.hbar))]
    with d hs hj hl hf hh
  exact ⟨hj, hl _ hs, hf, hh⟩

variable {c : Constants} {W : Windows} {d : ℕ}

theorem Late.width_le (h : Late c W d) : width (W.stage (2^d)) ≤ (2:ℝ)^Nat.sqrt d := by
  have hj : (W.stage (2^d) : ℝ)^128 ≤ (2:ℝ)^Nat.sqrt d :=
    (le_mul_of_one_le_left (by positivity) (by norm_num)).trans h.small
  have hnat : W.stage (2^d)^128 ≤ 2^Nat.sqrt d := by exact_mod_cast hj
  exact pow_le_pow_right₀ (by norm_num) ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hnat)

private theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

private theorem width_one_le (j : ℕ) : 1 ≤ width j := one_le_pow₀ (by norm_num)

private theorem band_mul_bounds {d j : ℕ} {k : Space3} (hk : k ∈ band d j) :
    (width j)⁻¹ ≤ (2:ℝ)^d * ‖k‖ ∧ (2:ℝ)^d * ‖k‖ < width j := by
  change ‖(2:ℝ)^d • k‖ ∈ Ico (width j)⁻¹ (width j) at hk
  simpa only [mem_Ico, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^d)] using hk

theorem Late.band_le (h : Late c W d) {k : Space3} (hk : k ∈ band d (W.stage (2^d))) :
    ‖k‖ ∈ Icc ((2:ℝ)^(2*d))⁻¹ 1 := by
  let r := (2:ℝ)^d
  have hr : 0 < r := by dsimp [r]; positivity
  have hw : width (W.stage (2^d)) ≤ r :=
    h.width_le.trans (pow_le_pow_right₀ (by norm_num) (Nat.sqrt_le_self d))
  obtain ⟨hlo, hhi⟩ := band_mul_bounds hk
  have hlow := (inv_anti₀ (width_pos _) hw).trans hlo
  change r⁻¹ ≤ r * ‖k‖ at hlow
  have hdiv : r⁻¹ / r ≤ ‖k‖ :=
    (div_le_iff₀ hr).mpr (by simpa only [mul_comm ‖k‖ r] using hlow)
  refine ⟨?_, ?_⟩
  · simpa only [r, div_eq_mul_inv, ← mul_inv, ← pow_add, ← Nat.two_mul] using hdiv
  · exact le_of_mul_le_mul_left (by simpa only [mul_one] using hhi.le.trans hw) hr

private theorem beta_bounds (j a : ℕ) (s : ℝ) : 0 ≤ beta j a s ∧ beta j a s ≤ 1 := by
  unfold beta step
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

private theorem beta_lower {j a : ℕ} {s : ℝ} (h : beta j a s ≠ 0) :
    1 < (j:ℝ)^a * s := by
  by_contra! hs
  exact h (by rw [beta, step_zero _ hs, zero_mul])

private theorem beta_pos_input {j a : ℕ} {s : ℝ} (h : beta j a s ≠ 0) : 0 < s := by
  by_contra! hs
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs))
    (zero_lt_one.trans (beta_lower h))

private theorem beta_upper {j a : ℕ} {s : ℝ} (h : beta j a s ≠ 0) :
    s < (j:ℝ)^a := by
  have hu : 1 < (j:ℝ)^a / s := by
    by_contra! hs
    exact h (by rw [beta, step_zero _ hs, mul_zero])
  simpa only [one_mul] using (lt_div_iff₀ (beta_pos_input h)).mp hu

private theorem normalizer_betas {j : ℕ} {s t : ℝ} (h : normalizer j s t ≠ 0) :
    beta j 128 s ≠ 0 ∧ beta j 32 t ≠ 0 := by
  constructor <;> intro hzero <;> exact h (by simp [normalizer, hzero])

private theorem normalizer_bound (j : ℕ) (s t : ℝ) : |normalizer j s t| ≤ (j:ℝ)^128 := by
  by_cases h : normalizer j s t = 0
  · rw [h, abs_zero]
    positivity
  · have hs := normalizer_betas h
    have hpos := beta_pos_input hs.1
    have hInv : s⁻¹ ≤ (j:ℝ)^128 := by
      rw [← one_div, div_le_iff₀ hpos]
      exact (beta_lower hs.1).le
    obtain ⟨h₀, h₁⟩ := beta_bounds j 128 s
    obtain ⟨h'₀, h'₁⟩ := beta_bounds j 32 t
    have hi := inv_nonneg.mpr hpos.le
    rw [normalizer, abs_of_nonneg (mul_nonneg (mul_nonneg hi h₀) h'₀)]
    exact (mul_le_of_le_one_right (mul_nonneg hi h₀) h'₁).trans
      ((mul_le_of_le_one_right hi h₁).trans hInv)

theorem gateValue_bound (c : Constants) (W : Windows) (start D : ℝ) (d : ℕ)
    {n : ℕ} (k : Shell n) : |gateValue c W start D d k| ≤ (W.stage (2^d) : ℝ)^128 := by
  dsimp only [gateValue]
  split
  · exact normalizer_bound _ _ _
  · rw [abs_zero]
    positivity

private theorem qBand_le_qGlobal (c : Constants) (d j : ℕ) {n : ℕ} (k : Shell n) :
    qBand c d j k ≤ qGlobal c d k := by
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (2:ℝ)^d)
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg c.quantum.le (le_min (norm_nonneg _) (by positivity))

private theorem load_le_scaled_count (c : Constants) (d : ℕ) {n : ℕ} (k : Shell n) :
    load c d k ≤ (n:ℝ) * c.hbar / (2:ℝ)^d := by
  calc
    _ ≤ ∑ _ : Fin n, c.hbar * ((2:ℝ)^d)⁻¹ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (min_le_right ‖k i‖ _) c.quantum.le
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, div_eq_mul_inv]

private theorem load_ge_active_count (c : Constants) (d j : ℕ) {n : ℕ} (k : Shell n) :
    ((trialActiveLegs (band d j) k).card : ℝ) * (c.hbar / ((2:ℝ)^d * width j)) ≤ load c d k := by
  let r := (2:ℝ)^d
  let F := trialActiveLegs (band d j) k
  have hr : 0 < r := by dsimp [r]; positivity
  have hw := width_pos j
  calc
    _ = ∑ _ ∈ F, c.hbar / (r * width j) := by simp [F, r]
    _ ≤ ∑ i ∈ F, c.hbar * min ‖k i‖ r⁻¹ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : k i ∈ band d j := (Finset.mem_filter.mp hi).2
      have hlo : (width j)⁻¹ ≤ r * ‖k i‖ := (band_mul_bounds hi').1
      have hmin : (width j)⁻¹ / r ≤ min ‖k i‖ r⁻¹ := le_min
        ((div_le_iff₀ hr).mpr (by simpa only [mul_comm ‖k i‖ r] using hlo))
        (by
          rw [← one_div r]
          exact div_le_div_of_nonneg_right
            ((inv_le_one₀ hw).mpr (width_one_le j)) hr.le)
      calc
        _ = c.hbar * ((width j)⁻¹ / r) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin c.quantum.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun i _ _ =>
      mul_nonneg c.quantum.le (le_min (norm_nonneg _) (by positivity))

theorem Late.gate_support (h : Late c W d) {start D : ℝ} {n : ℕ} {k : Shell n}
    (hk : gateValue c W start D d k ≠ 0) :
    let j := W.stage (2^d)
    k ∈ window c d n ∧ 4 < n ∧ 1 < (freeTotal c.hbar k).1 ∧
      ((trialActiveLegs (band d j) k).card : ℝ) / ((2:ℝ)^d)^2 ≤ allowance c j := by
  let r := (2:ℝ)^d
  let R := (2:ℝ)^Nat.sqrt d
  let j := W.stage r
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hRr : R ≤ r := pow_le_pow_right₀ (by norm_num) (Nat.sqrt_le_self d)
  have hbar := c.quantum
  have hnorm : normalizer j (qBand c d j k) (qGlobal c d k) ≠ 0 := by
    dsimp only [gateValue] at hk
    split at hk
    · exact hk
    · exact False.elim (hk rfl)
  obtain ⟨hB, hG⟩ := normalizer_betas hnorm
  have hlower : 1 < (j:ℝ)^128 * (load c d k / r) :=
    (beta_lower hB).trans_le (mul_le_mul_of_nonneg_left (qBand_le_qGlobal c d j k) (by positivity))
  have hload : 0 ≤ load c d k := Finset.sum_nonneg fun i _ =>
    mul_nonneg c.quantum.le (le_min (norm_nonneg _) (by positivity))
  have hJ : (j:ℝ)^128 ≤ R := calc
    _ ≤ 2 * (j:ℝ)^128 := le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg j) 128) (by norm_num)
    _ ≤ R := h.small
  have hJ₁ : 1 ≤ (j:ℝ) := by
    have hj : 3 ≤ j := h.stage
    exact_mod_cast (show 1 ≤ j by omega)
  have hJ₃₂ : (j:ℝ)^32 ≤ R :=
    (pow_le_pow_right₀ hJ₁ (by decide : 32 ≤ 128)).trans hJ
  have hlo : r ≤ R * load c d k := by
    rw [← mul_div_assoc] at hlower
    have hh := (lt_div_iff₀ hr).mp hlower
    rw [one_mul] at hh
    exact hh.le.trans (mul_le_mul_of_nonneg_right hJ hload)
  have hhi : load c d k ≤ (j:ℝ)^32 * r := (div_le_iff₀ hr).mp (beta_upper hG).le
  have hwindow : k ∈ window c d n :=
    ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right hJ₃₂ hr.le)⟩
  refine ⟨hwindow, ?_, ?_, ?_⟩
  · have hN : r ≤ (n:ℝ) * c.hbar := calc
      r ≤ R * load c d k := hlo
      _ ≤ R * ((n:ℝ) * c.hbar / r) :=
        mul_le_mul_of_nonneg_left (load_le_scaled_count c d k) hR.le
      _ ≤ r * ((n:ℝ) * c.hbar / r) := mul_le_mul_of_nonneg_right hRr (by positivity)
      _ = _ := by field_simp
    have hn : (4:ℝ) < n := lt_of_mul_lt_mul_right (h.large.trans_le hN) c.quantum.le
    exact_mod_cast hn
  · have hlt : Nat.sqrt d < d := by
      apply Nat.sqrt_lt.mpr
      have hd : 4 ≤ d := h.far
      have hh := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
      omega
    have hRlt : R < r := pow_lt_pow_right₀ (by norm_num) hlt
    have hE : R * 1 < R * (freeTotal c.hbar k).1 := by
      simpa only [mul_one] using hRlt.trans_le (window_entrance c hwindow)
    exact lt_of_mul_lt_mul_left hE hR.le
  · have hcount := (load_ge_active_count c d j k).trans hhi
    rw [← mul_div_assoc] at hcount
    have hm := (div_le_iff₀ (mul_pos hr (width_pos j))).mp hcount
    apply (div_le_div_iff₀ (pow_pos hr 2) hbar).mpr
    convert hm using 1
    ring

end QG.Scalar.Scattering.ParticleCalibration
