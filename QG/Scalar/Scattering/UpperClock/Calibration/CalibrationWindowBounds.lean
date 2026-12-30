import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationWindows
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Separation, energy and count bounds for the particle calibration windows. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel

theorem window_measurable (c : Constants) (d n : ℕ) : MeasurableSet (window c d n) := by
  have hL : Measurable (load c d : Shell n → ℝ) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      (((measurable_pi_apply i).norm).min measurable_const)
  exact (measurableSet_le measurable_const (measurable_const.mul hL)).inter
    (measurableSet_le hL measurable_const)

theorem window_perm (c : Constants) (d n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ window c d n ↔ k ∈ window c d n := by
  simp only [window, load, mem_ofPred_eq, Function.comp_apply,
    Equiv.sum_comp σ (fun i => c.hbar * min ‖k i‖ ((2 : ℝ)^d)⁻¹)]

private theorem load_antitone (c : Constants) {n : ℕ} (k : Shell n) :
    Antitone (fun d => load c d k) := by
  intro d e hde
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) hde))) c.quantum.le

private theorem window_disjoint_of_sqrt_gap (c : Constants) {d e : ℕ}
    (hgap : Nat.sqrt d + 2 ≤ Nat.sqrt e) (n : ℕ) :
    Disjoint (window c d n) (window c e n) := by
  have hd := Nat.lt_succ_sqrt d
  have he := Nat.sqrt_le e
  have hm := Nat.mul_le_mul_right (Nat.sqrt d + Nat.sqrt e + 1) hgap
  have hde : d + Nat.sqrt d + Nat.sqrt e + 1 ≤ e := by nlinarith
  have hlt : Nat.sqrt e + (Nat.sqrt d + d) < e := by omega
  refine Set.disjoint_left.mpr fun k hkd hke => ?_
  have h₁ := (load_antitone c k (show d ≤ e by omega)).trans hkd.2
  have h₂ := hke.1.trans (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^(Nat.sqrt e)))
  rw [← pow_add, ← pow_add] at h₂
  exact (not_lt_of_ge h₂) (pow_lt_pow_right₀ (by norm_num) hlt)

theorem window_disjoint (c : Constants) {d e : ℕ} (hne : Nat.sqrt d ≠ Nat.sqrt e)
    (hp : Nat.sqrt d % 2 = Nat.sqrt e % 2) (n : ℕ) :
    Disjoint (window c d n) (window c e n) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact window_disjoint_of_sqrt_gap c (by omega) n
  · exact (window_disjoint_of_sqrt_gap c (by omega) n).symm

theorem window_entrance (c : Constants) {d n : ℕ} {k : Shell n} (hk : k ∈ window c d n) :
    (2:ℝ)^d ≤ 2^(Nat.sqrt d) * (freeTotal c.hbar k).1 := by
  rw [Boson.freeTotal_time]
  exact hk.1.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) c.quantum.le)
    (by positivity))

private theorem window_load_bound (c : Constants) {d D n : ℕ} (hd : d ≤ D)
    {k : Shell n} (hk : k ∈ window c d n) : load c d k ≤ ((2:ℝ)^D)^2 := by
  refine hk.2.trans ?_
  rw [← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by have := Nat.sqrt_le_self d; omega)

theorem window_hardEnergy (c : Constants) {d D n : ℕ} {b : ℝ} (hd : d ≤ D)
    {k : Shell n} (hk : k ∈ window c d n) (hb : k ∈ exterior (hardEnergy c) b n) :
    (freeTotal c.hbar k).1 ≤ b + ((2:ℝ)^D)^3 := by
  let R := (2:ℝ)^D
  have hbar : 0 < c.hbar := c.quantum
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₁ : 1 ≤ R := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hcap : R⁻¹ ≤ ((2:ℝ)^d)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hd)
  have hleg (i : Fin n) :
      c.hbar * ‖k i‖ ≤ hardEnergy c (k i) + R * (c.hbar * min ‖k i‖ ((2:ℝ)^d)⁻¹) := by
    by_cases hi : 1 < ‖k i‖
    · rw [hardEnergy, ite_eq_left hi]
      exact le_add_of_nonneg_right (by positivity)
    · have hh : ‖k i‖ / R ≤ min ‖k i‖ ((2:ℝ)^d)⁻¹ := le_min
        (div_le_self (norm_nonneg _) hR₁)
        ((div_le_div_of_nonneg_right (le_of_not_gt hi) hR.le).trans (by simpa using hcap))
      calc
        _ ≤ c.hbar * (min ‖k i‖ ((2:ℝ)^d)⁻¹ * R) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mp hh) c.quantum.le
        _ = _ := by rw [hardEnergy, ite_eq_right hi]; ring
  have hb' : (∑ i, hardEnergy c (k i)) ≤ b := hb
  calc
    (freeTotal c.hbar k).1 = ∑ i, c.hbar * ‖k i‖ := Boson.freeTotal_time _
    _ ≤ ∑ i, (hardEnergy c (k i) + R * (c.hbar * min ‖k i‖ ((2:ℝ)^d)⁻¹)) :=
      Finset.sum_le_sum fun i _ => hleg i
    _ = (∑ i, hardEnergy c (k i)) + R * load c d k := by
      rw [Finset.sum_add_distrib, load, Finset.mul_sum]
    _ ≤ b + R * R^2 := add_le_add hb'
      (mul_le_mul_of_nonneg_left (window_load_bound c hd hk) hR.le)
    _ = b + ((2:ℝ)^D)^3 := by change b + R * R^2 = b + R^3; ring

theorem window_softCount (c : Constants) {d D n : ℕ} {b : ℝ} (hd : d ≤ D)
    {k : Shell n} (hk : k ∈ window c d n) (hb : k ∈ exterior (softCount (2*D)) b n) :
    (n:ℝ) ≤ b + ((2:ℝ)^D)^4 / c.hbar := by
  let R := (2:ℝ)^D
  have hbar : 0 < c.hbar := c.quantum
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₂ : (2:ℝ)^(2*D) = R^2 := by rw [Nat.mul_comm, pow_mul]
  have hcap : (R^2)⁻¹ ≤ ((2:ℝ)^d)⁻¹ := by
    rw [← hR₂]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hleg (i : Fin n) :
      1 ≤ softCount (2*D) (k i) + R^2 / c.hbar * (c.hbar * min ‖k i‖ ((2:ℝ)^d)⁻¹) := by
    by_cases hi : ‖k i‖ < ((2:ℝ)^(2*D))⁻¹
    · rw [softCount, ite_eq_left hi]
      exact le_add_of_nonneg_right (by positivity)
    · have hh : (R^2)⁻¹ ≤ min ‖k i‖ ((2:ℝ)^d)⁻¹ :=
        le_min (hR₂ ▸ le_of_not_gt hi) hcap
      calc
        1 = R^2 * (R^2)⁻¹ := (mul_inv_cancel₀ (pow_ne_zero _ hR.ne')).symm
        _ ≤ R^2 * min ‖k i‖ ((2:ℝ)^d)⁻¹ := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by rw [softCount, ite_eq_right hi, zero_add]; field_simp [hbar.ne']
  have hb' : (∑ i, softCount (2*D) (k i)) ≤ b := hb
  calc
    (n:ℝ) = ∑ _ : Fin n, (1:ℝ) := by simp
    _ ≤ ∑ i, (softCount (2*D) (k i) + R^2 / c.hbar * (c.hbar * min ‖k i‖ ((2:ℝ)^d)⁻¹)) :=
      Finset.sum_le_sum fun i _ => hleg i
    _ = (∑ i, softCount (2*D) (k i)) + R^2 / c.hbar * load c d k := by
      rw [Finset.sum_add_distrib, load, Finset.mul_sum]
    _ ≤ b + R^2 / c.hbar * R^2 := add_le_add hb'
      (mul_le_mul_of_nonneg_left (window_load_bound c hd hk) (by positivity))
    _ = b + ((2:ℝ)^D)^4 / c.hbar := by change b + R^2 / c.hbar * R^2 = b + R^4 / c.hbar; ring

theorem late_stage : ∀ᶠ d : ℕ in atTop, ∀ j : ℕ,
    (j:ℝ) ≤ 1 + Real.log (1+(2:ℝ)^d) → 2*(j:ℝ)^128 ≤ (2:ℝ)^(Nat.sqrt d) := by
  have harg : Tendsto (fun d : ℕ => (Nat.sqrt d : ℝ) + 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop (m*m)] with d hd
    have hs : (m:ℝ) ≤ (Nat.sqrt d : ℝ) := by exact_mod_cast Nat.le_sqrt.mpr hd
    linarith
  have hdom := (isLittleO_pow_exp_pos_mul_atTop 256
    (Real.log_pos (by norm_num : (1:ℝ) < 2))).bound (by norm_num : 0 < (1:ℝ)/8)
  filter_upwards [harg.eventually hdom] with d hd
  intro j hj
  have hlog : Real.log (1+(2:ℝ)^d) ≤ (d:ℝ) + 1 := calc
    _ ≤ Real.log ((2:ℝ)^(d+1)) := Real.log_le_log (by positivity) (by
      rw [pow_succ]
      have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d)
      linarith)
    _ = ((d:ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
    _ ≤ (d:ℝ) + 1 := mul_le_of_le_one_right (by positivity) (by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at h
      exact h)
  have hds : (d:ℝ) < ((Nat.sqrt d : ℝ) + 1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' d
  have hs₀ : 0 ≤ (Nat.sqrt d : ℝ) := by positivity
  have hj' : (j:ℝ) ≤ ((Nat.sqrt d : ℝ) + 2)^2 := by nlinarith only [hj, hlog, hds, hs₀]
  have hexp : Real.exp (Real.log 2 * ((Nat.sqrt d : ℝ) + 2)) = 4 * (2:ℝ)^(Nat.sqrt d) := calc
    _ = Real.exp (((Nat.sqrt d + 2 : ℕ) : ℝ) * Real.log 2) := by push_cast; exact congrArg Real.exp (mul_comm _ _)
    _ = _ := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num), pow_add, show (2:ℝ)^2 = 4 by norm_num]
      exact mul_comm _ _
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ ((Nat.sqrt d : ℝ) + 2)^256), hexp,
    abs_of_nonneg (by positivity : 0 ≤ 4 * (2:ℝ)^(Nat.sqrt d))] at hd
  calc
    2 * (j:ℝ)^128 ≤ 2 * (((Nat.sqrt d : ℝ) + 2)^2)^128 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj' _) (by norm_num)
    _ = 2 * ((Nat.sqrt d : ℝ) + 2)^256 := by rw [← pow_mul]
    _ ≤ 2 * (1 / 8 * (4 * (2:ℝ)^(Nat.sqrt d))) :=
      mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = (2:ℝ)^(Nat.sqrt d) := by
      rw [← mul_assoc, ← mul_assoc]
      norm_num

end QG.Scalar.Scattering.ParticleCalibration
