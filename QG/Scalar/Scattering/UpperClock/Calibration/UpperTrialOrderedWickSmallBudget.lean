import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

/-! Choice of the small relative budget once the two removal constants
are expressed in their original physical units. -/

noncomputable section
open QG.Recognition

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion
open private trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

private theorem trialOrderedAbsBias_le {j : ℕ} (hj : 3 ≤ j) :
    |trialOrderedBiasCorrection j| ≤ 1 := by
  have h₃ : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have he₁ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he₃ : (6 : ℝ) ≤ Real.exp (j : ℝ) := by
    calc
      (6 : ℝ) ≤ 2^3 := by norm_num
      _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) he₁ 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr h₃
  have he : Real.exp (-(j : ℝ)) ≤ 1/6 := by
    rw [Real.exp_neg, show (1/6 : ℝ) = (6 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) he₃
  have hd : 0 < 1 - 3 * Real.exp (-(j : ℝ)) := by linarith
  unfold trialOrderedBiasCorrection
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hd.le)]
  apply (div_le_iff₀ hd).mpr
  linarith

private theorem trialOrderedAbsDamping_le (j : ℕ) : |trialOrderedDamping j| ≤ 1 := by
  have h : 1 ≤ bandScale j :=
    Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h₅ := one_le_pow₀ (n := 500) h
  unfold trialOrderedDamping
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h₅))]
  exact inv_le_one_of_one_le₀ h₅

private theorem trialOrderedAbsGuard_le {a : ℝ} (j : ℕ) :
    |trialOrderedGuard a j| ≤ Real.sqrt a := by
  have h : Real.exp (-(j : ℝ)/2) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  unfold trialOrderedGuard
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h

/-- The mass saturation is chosen first, followed by the physical scale
and reserve threshold. The resulting bound holds at every later stage
where the reserve can be installed. -/
private theorem rawBudget (c : Constants) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ > 0, ∃ a₀ > 0, ∃ bmin > 0,
      b₀ = ε/48 ∧ ∀ {a b : ℝ} {j : ℕ}, 0 < a → a ≤ a₀ → bmin ≤ b → 3 ≤ j →
      (9/7 : ℝ) * ((1 + |trialOrderedBiasCorrection j| + |trialOrderedDamping j|) *
          (2*b₀*a^3) + |trialOrderedGuard a j| * (4*c.mass*a)^3 +
          b⁻¹ * (4*c.mass*a)^3) ≤ ε*a^3 := by
  let M := (4*c.mass)^3
  have hM : 0 ≤ M := pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) _
  let t := ε/(16*(M+1))
  have ht : 0 < t := by positivity
  refine ⟨ε/48, by positivity, t^2, sq_pos_of_pos ht, t⁻¹, inv_pos.mpr ht, rfl, ?_⟩
  intro a b j ha ha₀ hb hj
  have hsmall : Real.sqrt a ≤ t := (Real.sqrt_le_sqrt ha₀).trans_eq (Real.sqrt_sq ht.le)
  have hreserve : b⁻¹ ≤ t := (inv_anti₀ (inv_pos.mpr ht) hb).trans_eq (inv_inv t)
  have htM : t*M ≤ ε/16 := by
    have hm1 : M ≤ M+1 := le_add_of_nonneg_right zero_le_one
    calc
      _ ≤ t*(M+1) := mul_le_mul_of_nonneg_left hm1 ht.le
      _ = ε/16 := by dsimp [t]; field_simp
  have hA : (1 + |trialOrderedBiasCorrection j| + |trialOrderedDamping j|) ≤ 3 := by
    linarith [trialOrderedAbsBias_le hj, trialOrderedAbsDamping_le j]
  have hG := (trialOrderedAbsGuard_le (a := a) j).trans hsmall
  have hscale : (4*c.mass*a)^3 = M*a^3 := mul_pow _ _ _
  rw [hscale]
  have h₁ := mul_le_mul_of_nonneg_right hA (show 0 ≤ 2*(ε/48)*a^3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hG hM).trans htM) (pow_nonneg ha.le 3)
  have h₃ := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hreserve hM).trans htM) (pow_nonneg ha.le 3)
  calc
    _ ≤ (9/7 : ℝ) * (3*(2*(ε/48)*a^3) + (ε/16)*a^3 + (ε/16)*a^3) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ ?_) ?_) (by norm_num)
      · simpa only [mul_assoc] using h₂
      · simpa only [mul_assoc] using h₃
    _ = (9/28 : ℝ) * (ε*a^3) := by ring
    _ ≤ ε*a^3 := mul_le_of_le_one_left (by positivity) (by norm_num)

theorem exists_trialOrderedWick_smallBudget (c : Constants) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ > 0, ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a b : ℝ} {j : ℕ}, 0 < a → a ≤ a₀ → bmin ≤ b → 3 ≤ j →
      (9/7 : ℝ) * ((1 + |trialOrderedBiasCorrection j| + |trialOrderedDamping j|) *
          (2*b₀*a^3) + |trialOrderedGuard a j| * (4*c.mass*a)^3 +
          b⁻¹ * (4*c.mass*a)^3) ≤ ε*a^3 := by
  obtain ⟨b₀,hb₀,a₀,ha₀,bmin,hmin,_,h⟩ := rawBudget c hε
  exact ⟨b₀,hb₀,a₀,ha₀,bmin,hmin,h⟩

/-- Pay the actual physical norm after returning the Planck copy to
energy units. The raw saturation coefficient precedes the small scale. -/
theorem exists_trialOrderedEnergy_smallBudget (c : Constants) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ > 0, ∃ a₀ > 0, ∃ bmin > 0,
      b₀ = c.mass^2 * ε / 48 ∧
      ∀ {a b : ℝ} {j : ℕ}, 0 < a → a ≤ a₀ → bmin ≤ b → 3 ≤ j →
      c.mass⁻¹ ^ 2 * ((9/7 : ℝ) * ((1 + |trialOrderedBiasCorrection j| +
        |trialOrderedDamping j|) * (2*b₀*a^3) + |trialOrderedGuard a j| * (4*c.mass*a)^3 +
          b⁻¹ * (4*c.mass*a)^3)) ≤ ε*a^3 := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨b₀,hb₀,a₀,ha₀,bmin,hmin,hb,h⟩ :=
    rawBudget c (mul_pos (sq_pos_of_pos hm) hε)
  refine ⟨b₀,hb₀,a₀,ha₀,bmin,hmin,hb,fun ha ha' hmin' hj => ?_⟩
  refine (mul_le_mul_of_nonneg_left (h ha ha' hmin' hj) (sq_nonneg _)).trans_eq ?_
  field_simp

end QG.Scalar.Scattering
