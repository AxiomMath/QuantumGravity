import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

/-! The active calibration dyads on a physical energy window have a
polynomially bounded ratio between the observation scale and trial radius. -/

noncomputable section

open Filter
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering.ParticleCalibration
open private beta_lower beta_upper normalizer_betas from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

set_option autoImplicit false

private theorem calibration_energy_le_load (c : Constants) (d : ℕ) {m : ℕ} (k : Shell m) :
    (freeTotal c.hbar k).1 ≤ load c d k + (2:ℝ)^d / c.hbar * ∑ i, (c.hbar * ‖k i‖)^2 := by
  let r := (2:ℝ)^d
  have hr : 0 < r := by dsimp [r]; positivity
  have hbar : 0 < c.hbar := c.quantum
  rw [Boson.freeTotal_time, load, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change c.hbar * ‖k i‖ ≤ c.hbar * min ‖k i‖ r⁻¹ + r / c.hbar * (c.hbar * ‖k i‖)^2
  by_cases hi : ‖k i‖ ≤ r⁻¹
  · rw [min_eq_left hi]
    exact le_add_of_nonneg_right (by positivity)
  · have hi' := le_of_not_ge hi
    have hLeg : 1 ≤ ‖k i‖ * r := (div_le_iff₀ hr).mp (by simpa only [one_div] using hi')
    rw [min_eq_right hi']
    calc
      _ = 1 * (c.hbar * ‖k i‖) := by rw [one_mul]
      _ ≤ (‖k i‖ * r) * (c.hbar * ‖k i‖) := mul_le_mul_of_nonneg_right hLeg (by positivity)
      _ = r / c.hbar * (c.hbar * ‖k i‖)^2 := by field_simp [hbar.ne']
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The active dyads on a squared-energy cap lie between the two reciprocal
stage powers, uniformly in particle number and shell momentum. -/
theorem orbit_calibration_support (c : Constants) (W : Canonical.RadialDelay.Windows)
    (start D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, ∀ (d : ℕ), Scattering.ParticleCalibration.Late c W d →
      ∀ {m : ℕ} {k : Shell m}, η*l ≤ (freeTotal c.hbar k).1 →
      (freeTotal c.hbar k).1 ≤ 2*l → (∑ i, (c.hbar * ‖k i‖)^2) ≤ D^2 →
      gateValue c W start D d k ≠ 0 →
      let j : ℝ := W.stage (2^d)
      (j^34)⁻¹ ≤ l/(2:ℝ)^d ∧ l/(2:ℝ)^d ≤ j^34 := by
  let B := D^2 / c.hbar
  have hB : 0 ≤ B := div_nonneg (sq_nonneg D) c.quantum.le
  have hPow : Tendsto (fun d : ℕ => (2:ℝ)^d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hStage : Tendsto (fun d : ℕ => (W.stage ((2:ℝ)^d) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp hPow)
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hStage.eventually_ge_atTop (max B (2 / η)))
  let r₀ := (2:ℝ)^d₀
  let j₀ : ℝ := W.stage r₀
  filter_upwards [eventually_gt_atTop (((j₀^32 + B) * r₀) / η),
    eventually_ge_atTop (0:ℝ)] with l hl hl₀
  intro d hLate m k hElo hEhi hSq hGate
  let r := (2:ℝ)^d
  let j : ℝ := W.stage r
  have hr : 0 < r := by dsimp [r]; positivity
  have hj₃ : (3:ℝ) ≤ j := by
    change (3:ℝ) ≤ (W.stage ((2:ℝ)^d) : ℝ)
    exact_mod_cast hLate.stage
  have hj₁ : 1 ≤ j := by linarith only [hj₃]
  have hj : 0 < j := zero_lt_one.trans_le hj₁
  have hNorm : normalizer (W.stage r) (qBand c d (W.stage r) k) (qGlobal c d k) ≠ 0 := by
    dsimp only [gateValue] at hGate
    split at hGate
    · exact hGate
    · exact False.elim (hGate rfl)
  have hBeta := (normalizer_betas hNorm).2
  have hFloor : 1 < j^32 * (load c d k / r) := beta_lower hBeta
  rw [← mul_div_assoc] at hFloor
  have hRadius : r ≤ j^32 * load c d k := by
    simpa only [one_mul] using ((lt_div_iff₀ hr).mp hFloor).le
  have hLoad : load c d k ≤ (freeTotal c.hbar k).1 := by
    rw [load, Boson.freeTotal_time]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) c.quantum.le
  have hj₂ : (2:ℝ) ≤ j^2 :=
    (show (2:ℝ) ≤ j by linarith only [hj₃]).trans (le_self_pow₀ hj₁ (by decide))
  refine ⟨?_, ?_⟩
  · change (j^34)⁻¹ ≤ l / r
    rw [← one_div, div_le_div_iff₀ (pow_pos hj 34) hr, one_mul]
    calc
      r ≤ j^32 * load c d k := hRadius
      _ ≤ j^32 * (2*l) := mul_le_mul_of_nonneg_left (hLoad.trans hEhi) (pow_nonneg hj.le 32)
      _ = (2 * j^32) * l := by ring
      _ ≤ (j^2 * j^32) * l := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hj₂ (pow_nonneg hj.le 32)) hl₀
      _ = l * j^34 := by rw [← pow_add, mul_comm]
  have hLoadCap : load c d k ≤ j^32 * r := (div_le_iff₀ hr).mp (beta_upper hBeta).le
  have hEnergyCap : η*l ≤ (j^32 + B) * r := calc
    _ ≤ (freeTotal c.hbar k).1 := hElo
    _ ≤ load c d k + r / c.hbar * ∑ i, (c.hbar * ‖k i‖)^2 := calibration_energy_le_load c d k
    _ ≤ j^32 * r + r / c.hbar * D^2 :=
      add_le_add hLoadCap (mul_le_mul_of_nonneg_left hSq (div_nonneg hr.le c.quantum.le))
    _ = _ := by dsimp [B]; ring
  have hd : d₀ ≤ d := by
    by_contra! hEarly
    have hr₀ : r ≤ r₀ := pow_le_pow_right₀ (by norm_num) hEarly.le
    have hj₀ : j ≤ j₀ := by
      change (W.stage r : ℝ) ≤ (W.stage r₀ : ℝ)
      exact_mod_cast W.increasing hr₀
    have hBound := mul_le_mul (add_le_add (pow_le_pow_left₀ hj.le hj₀ 32) le_rfl) hr₀
      hr.le (add_nonneg (pow_nonneg (hj.le.trans hj₀) 32) hB)
    exact (not_lt_of_ge (hEnergyCap.trans hBound))
      (by simpa only [mul_comm η l] using (div_lt_iff₀ hη).mp hl)
  have hLarge : max B (2 / η) ≤ j := hd₀ d hd
  have hBStage : B ≤ j^32 := (le_max_left _ _).trans
    (hLarge.trans (le_self_pow₀ hj₁ (by decide)))
  have hStageTwo : 2 ≤ η * j^2 := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp ((le_max_right _ _).trans
      (hLarge.trans (le_self_pow₀ hj₁ (by decide))))
  have hUpper : j^32 + B ≤ η * j^34 := calc
    _ ≤ 2 * j^32 := by linarith only [hBStage]
    _ ≤ (η * j^2) * j^32 := mul_le_mul_of_nonneg_right hStageTwo (pow_nonneg hj.le 32)
    _ = _ := by rw [mul_assoc, ← pow_add]
  change l / r ≤ j^34
  apply (div_le_iff₀ hr).mpr
  apply le_of_mul_le_mul_left _ hη
  rw [← mul_assoc]
  exact hEnergyCap.trans (mul_le_mul_of_nonneg_right hUpper hr.le)

end QG.Scalar.Dynamics.Einstein
