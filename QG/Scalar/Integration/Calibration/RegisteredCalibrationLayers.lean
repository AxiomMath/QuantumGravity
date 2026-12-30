import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

/-! Volume I · Calibration. Measure the energy in a finite prefix by differences of the
truncated leg energies. A row either leaves the difference unchanged leg by leg or has a
uniform cap on its range. The caps telescope without counting the multiplicity of soft
legs. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredCalibration

open ScalarModel Canonical.RadialDelay Scattering Scattering.ParticleCalibration
open private band_mul_bounds from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

set_option autoImplicit false
set_option maxHeartbeats 800000

variable (c : Constants)

def soft (l : ℕ) (z : Space3) : ℝ := c.hbar * min ‖z‖ ((2:ℝ)^l)⁻¹

def layer (l : ℕ) (z : Space3) : ℝ := soft c l z - soft c (l+1) z

theorem soft_measurable (l : ℕ) : Measurable (soft c l) :=
  measurable_const.mul (measurable_id.norm.min measurable_const)

theorem layer_measurable (l : ℕ) : Measurable (layer c l) :=
  (soft_measurable c l).sub (soft_measurable c (l+1))

theorem soft_le (l : ℕ) (z : Space3) : soft c l z ≤ c.hbar * ‖z‖ :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) c.quantum.le

theorem layer_le (l : ℕ) (z : Space3) : layer c l z ≤ soft c l z :=
  sub_le_self _ (mul_nonneg c.quantum.le (le_min (norm_nonneg _) (by positivity)))

variable {c} {m d l n : ℕ} {k : Shell n}

/-- For a row below the layer, even the lower truncated energy
equals the untruncated one on every changed leg. -/
theorem layer_zero {W : Windows} (hd : Late c W d) (hl : l + 1 + d.sqrt ≤ d)
    {z : Space3} (hz : z ∈ band d (W.stage (2^d))) : layer c l z = 0 := by
  have h₁ : ‖z‖ ≤ ((2:ℝ)^(l+1))⁻¹ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d)
    refine ((band_mul_bounds hz).2.le.trans hd.width_le).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add, Nat.add_comm]
    exact pow_le_pow_right₀ (by norm_num) hl
  have h₀ : ‖z‖ ≤ ((2:ℝ)^l)⁻¹ := h₁.trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))
  simp only [layer, soft, min_eq_left h₀, min_eq_left h₁, sub_self]

/-- A single threshold on the entire block, including both signs
and all spectator configurations in the original window. -/
theorem soft_window (hd : d < m*m) (hl : d ≤ l + 1 + d.sqrt) (hk : k ∈ window c d n) :
    (∑ i, soft c l (k i)) ≤ (2:ℝ)^((m+1)^2) := by
  have hr := Nat.sqrt_lt.mpr hd
  have hdiv : ((2:ℝ)^l)⁻¹ ≤ 2^(m+1) * ((2:ℝ)^d)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (2:ℝ)^(m+1) * load c d k := by
      rw [load, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold soft
      rw [mul_left_comm ((2:ℝ)^(m+1)) c.hbar]
      refine mul_le_mul_of_nonneg_left ?_ c.quantum.le
      rcases le_total ‖k i‖ ((2:ℝ)^d)⁻¹ with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans
          (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num)))
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans hdiv
    _ ≤ (2:ℝ)^(m+1) * (2^d.sqrt * 2^d) := mul_le_mul_of_nonneg_left hk.2 (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- Closed cap for the ordinary energy after the orbit. The cutoff
at m² is included, so arbitrarily many very soft spectators are allowed. -/
theorem layers_total {b : ℝ} (hard : k ∈ exterior (hardEnergy c) b n)
    (tail : k ∈ exterior (soft c (m*m)) b n)
    (layers : ∀ l, k ∈ exterior (layer c l) b n) :
    (freeTotal c.hbar k).1 ≤ (((m*m:ℕ):ℝ)+2) * b := by
  have total : (freeTotal c.hbar k).1 ≤ (∑ i, hardEnergy c (k i)) + load c 0 k := by
    rw [Boson.freeTotal_time, load, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [hardEnergy, pow_zero, inv_one]
    split
    · exact le_add_of_nonneg_right (mul_nonneg c.quantum.le
        (le_min (norm_nonneg _) zero_le_one))
    · rename_i h
      rw [zero_add, min_eq_left (le_of_not_gt h)]
  have telescoping : load c 0 k - load c (m*m) k ≤ ((m*m:ℕ):ℝ) * b := by
    rw [← Finset.sum_range_sub' (fun l => load c l k) (m*m)]
    refine (Finset.sum_le_sum (g := fun _ => b) fun l _ => ?_).trans_eq ?_
    · rw [load, load, ← Finset.sum_sub_distrib]
      exact layers l
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change (∑ i, hardEnergy c (k i)) ≤ b at hard
  change load c (m*m) k ≤ b at tail
  linarith only [total, hard, tail, telescoping]

end QG.Scalar.Integration.RegisteredCalibration
