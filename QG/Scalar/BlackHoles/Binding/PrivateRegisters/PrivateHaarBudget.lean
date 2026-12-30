import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateStage

/-! Dimension and simultaneous concentration budgets for the fixed-stage subspace. -/

noncomputable section

open Filter
open QG.Canonical.BindingRanges (scale)

namespace QG.Scalar.Binding.PrivateHaarBudget

open PrivateStage (loss cost radix loss_pos log_radix_le)
open private inv_bounds mesh_le from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateStage

/-- The source rank accommodates all compression columns, and its
concentration exponent dominates the net and mode count at every fixed
inverse-power accuracy. The scale floor depends only on the stage and powers. -/
theorem eventually_fits {k : ℕ} (hk : 0 < k) (N M : ℕ) :
    ∀ᶠ m : ℕ in atTop, let a := scale m
      ∀ D : ℕ, (4 * Real.pi - 3 * loss k) * a^2 ≤ Real.log D →
        let d := cost k m + 1
        d ≤ D ∧ ∀ L : ℕ, Real.log L ≤ a^M →
          (L : ℝ) * 9^(2*d) * (2 * Real.exp (-(D : ℝ) * (1/a^N)^2 / 256)) < 1 := by
  let δ := loss k
  let rate := 4 * Real.pi - 3 * δ
  have hδ : 0 < δ := loss_pos hk
  have hr : 1 ≤ rate - δ := by
    dsimp only [rate, δ]
    obtain ⟨hinv, hloss⟩ := inv_bounds hk
    linarith only [hinv, hloss, Real.pi_gt_three]
  have hscale : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop k, hscale.eventually_ge_atTop 1,
    (hscale.const_mul_atTop hδ).eventually_ge_atTop 1402,
    ((Real.tendsto_exp_div_pow_atTop (M + 2*N)).comp hscale).eventually_ge_atTop 16384]
    with m hm ha hfloor hpoly
  dsimp only
  intro D hD
  let a := scale m
  let d := cost k m + 1
  let costBound := Real.exp ((rate - δ) * a^2)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hm1 : 1 ≤ m := hk.trans_le hm
  have hpoly' : 16384 * a^(M + 2*N) ≤ Real.exp a :=
    (le_div_iff₀ (pow_pos ha0 _)).mp hpoly
  have hDpos : 0 < D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, Real.log_zero] at hD
    have hrate : 0 < rate := by linarith only [hr, hδ]
    exact (mul_pos hrate (sq_pos_of_pos ha0)).not_ge hD
  have hDreal : (0 : ℝ) < D := Nat.cast_pos.mpr hDpos
  have hDexp : Real.exp (rate * a^2) ≤ (D : ℝ) :=
    (Real.le_log_iff_exp_le hDreal).mp hD
  have hradix : (radix k m : ℝ) ≤
      Real.exp ((4 * Real.pi - (k : ℝ)⁻¹) * a^2) :=
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (PrivateStage.radix_pos hk m))).mp
      (log_radix_le hk m)
  have hcost : (cost k m : ℝ) ≤ costBound := by
    calc
      _ ≤ (radix k m : ℝ) * Real.exp (1402*a) :=
        (Nat.cast_le.mpr (mesh_le k m)).trans
          (PrivateBudget.cost_le_exp hm1 (hm.trans (Nat.le_succ m)) _)
      _ ≤ Real.exp ((4 * Real.pi - (k : ℝ)⁻¹) * a^2) * Real.exp (1402*a) :=
        mul_le_mul_of_nonneg_right hradix (Real.exp_nonneg _)
      _ = Real.exp ((4 * Real.pi - (k : ℝ)⁻¹) * a^2 + 1402*a) := (Real.exp_add _ _).symm
      _ ≤ costBound := by
        apply Real.exp_le_exp.mpr
        have hgap : 1402*a ≤ δ*a^2 := by
          nlinarith only [mul_le_mul_of_nonneg_right hfloor ha0.le]
        have hinv := mul_le_mul_of_nonneg_right (inv_bounds hk).2 (sq_nonneg a)
        change _ ≤ (rate - δ) * a^2
        dsimp only [rate]
        change 8 * δ * a^2 ≤ (k : ℝ)⁻¹ * a^2 at hinv
        linarith only [hgap, hinv, mul_nonneg hδ.le (sq_nonneg a)]
  have hcostBound : 1 ≤ costBound :=
    Real.one_le_exp (mul_nonneg (zero_le_one.trans hr) (sq_nonneg a))
  have hd : (d : ℝ) ≤ 2*costBound := by
    dsimp only [d]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hcost, hcostBound]
  have hsquare : a ≤ a^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha ha0.le]
  have hrate : 1 ≤ rate := by linarith only [hr, hδ]
  have hDexp' : Real.exp a ≤ (D : ℝ) :=
    (Real.exp_le_exp.mpr (hsquare.trans
      (le_mul_of_one_le_left (sq_nonneg a) hrate))).trans hDexp
  have hgap' : a ≤ δ*a^2 := by
    have h : 1 ≤ δ*a := (by norm_num : (1 : ℝ) ≤ 1402).trans hfloor
    nlinarith only [mul_le_mul_of_nonneg_right h ha0.le]
  let decay := (D : ℝ) / (256*a^(2*N))
  have hden : 0 < 256*a^(2*N) := by positivity
  have hDecay : 0 < decay := div_pos hDreal hden
  have hModes : 64*a^M ≤ decay := by
    apply (le_div_iff₀ hden).mpr
    calc
      _ = 16384*a^(M + 2*N) := by rw [pow_add]; ring
      _ ≤ Real.exp a := hpoly'
      _ ≤ (D : ℝ) := hDexp'
  have hColumns : 64*costBound ≤ decay := by
    apply (le_div_iff₀ hden).mpr
    have hfactor : 16384*a^(2*N) ≤ Real.exp (δ*a^2) :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ha (by omega : 2*N ≤ M + 2*N)) (by norm_num)).trans
        (hpoly'.trans (Real.exp_le_exp.mpr hgap'))
    calc
      _ = costBound * (16384*a^(2*N)) := by ring
      _ ≤ costBound * Real.exp (δ*a^2) := mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = Real.exp (rate*a^2) := by
        dsimp only [costBound]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ (D : ℝ) := hDexp
  refine ⟨?_, ?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    have hden1 : 1 ≤ 256*a^(2*N) :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha)
    exact hd.trans ((show 2*costBound ≤ decay by linarith only [hColumns, hcostBound]).trans
      (div_le_self hDreal.le hden1))
  · intro L hL
    by_cases hL0 : L = 0
    · simp [hL0]
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
    have hterm : 2*(d : ℝ)*Real.log 9 ≤ 36*costBound :=
      (mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num)) (by positivity)).trans
        (by linarith only [hd])
    have hlog2 : Real.log 2 ≤ a^M := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      exact (h.trans_eq (by norm_num)).trans (one_le_pow₀ ha)
    have hexponent : -(D : ℝ) * (1/a^N)^2 / 256 = -decay := by
      dsimp only [decay]
      rw [one_div, inv_pow, ← pow_mul, Nat.mul_comm N 2]
      ring
    rw [hexponent, ← Real.exp_zero]
    apply (Real.log_lt_iff_lt_exp (by positivity)).mp
    rw [Real.log_mul (by positivity : (L : ℝ) * 9^(2*d) ≠ 0) (by positivity),
      Real.log_mul hLpos.ne' (by positivity),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hterm, hlog2, hModes, hColumns, hL, hDecay]

end QG.Scalar.Binding.PrivateHaarBudget
