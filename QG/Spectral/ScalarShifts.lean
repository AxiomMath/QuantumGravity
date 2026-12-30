import QG.Recognition.JointDomains

/-! Scalar estimates for the shifted number weights in the root-exponential bound. -/

noncomputable section
open scoped Topology

namespace QG.Spectral

/-- A shift proportional to the available power makes the relative variation
uniformly small across jumps of bounded size. -/
theorem shiftedWeightVariation (l : ℕ) {J δ : ℝ} (hJ : 0 ≤ J) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m j : ℕ), j ≤ l * m → ∀ x y : ℝ,
      1 ≤ x → 1 ≤ y → |x - y| ≤ J →
        |(x + K * ((m : ℝ) + 1)) ^ j / (y + K * ((m : ℝ) + 1)) ^ j - 1| ≤ δ := by
  obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.mp Real.continuous_exp.continuousAt δ hδ
  let L := (l : ℝ) * J
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hJ
  let K := 1 + L / ε
  have hK : 1 ≤ K := le_add_of_nonneg_right (div_nonneg hL hε.le)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hsmall : L / K < ε := by
    apply (div_lt_iff₀ hK0).mpr
    have h : ε * K = ε + L := by
      dsimp [K]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
    rw [h]
    linarith
  refine ⟨K, hK, ?_⟩
  intro m j hj x y hx hy hxy
  let M := (m : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hKM : 0 < K * M := mul_pos hK0 hM
  let X := x + K * M
  let Y := y + K * M
  have hX : K * M ≤ X := le_add_of_nonneg_left (zero_le_one.trans hx)
  have hY : K * M ≤ Y := le_add_of_nonneg_left (zero_le_one.trans hy)
  have hX0 := hKM.trans_le hX
  have hY0 := hKM.trans_le hY
  have hlog (u v : ℝ) (hu : 0 < u) (hv : K * M ≤ v) (h : u - v ≤ J) :
      Real.log u - Real.log v ≤ J / (K * M) := by
    have hv0 := hKM.trans_le hv
    rw [← Real.log_div hu.ne' hv0.ne']
    calc
      _ ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu hv0)
      _ = (u - v) / v := div_sub_one hv0.ne'
      _ ≤ J / v := div_le_div_of_nonneg_right h hv0.le
      _ ≤ J / (K * M) := div_le_div_of_nonneg_left hJ hKM hv
  have hXY : X - Y = x - y := by dsimp [X, Y]; ring
  have habs : |Real.log X - Real.log Y| ≤ J / (K * M) := by
    apply abs_le.mpr
    constructor
    · have hYX : Y - X ≤ J := by linarith only [hXY, (abs_le.mp hxy).1]
      linarith only [hlog Y X hY0 hX hYX]
    · exact hlog X Y hX0 hY (by rw [hXY]; exact (abs_le.mp hxy).2)
  have hjM : (j : ℝ) ≤ (l : ℝ) * M := by
    calc
      _ ≤ (l : ℝ) * (m : ℝ) := by exact_mod_cast hj
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
  let z := (j : ℝ) * (Real.log X - Real.log Y)
  have hz : |z| < ε := by
    refine lt_of_le_of_lt ?_ hsmall
    rw [show z = (j : ℝ) * (Real.log X - Real.log Y) from rfl, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg j)]
    calc
      _ ≤ ((l : ℝ) * M) * (J / (K * M)) :=
        mul_le_mul hjM habs (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hM.le)
      _ = L / K := by dsimp [L]; field_simp [hK0.ne', hM.ne']
  have hexp : Real.exp z = X ^ j / Y ^ j := by
    change Real.exp ((j : ℝ) * (Real.log X - Real.log Y)) = _
    rw [← Real.log_div hX0.ne' hY0.ne', Real.exp_nat_mul, Real.exp_log (div_pos hX0 hY0), div_pow]
  have hf := he (show dist z 0 < ε by simpa only [Real.dist_eq, sub_zero] using hz)
  change |X ^ j / Y ^ j - 1| ≤ δ
  rw [← hexp]
  exact le_of_lt (by simpa only [Real.dist_eq, Real.exp_zero] using hf)

/-- A square-root exponential absorbs the shifted power at quadratic cost in
the power index. -/
theorem shiftedWeightAbsorb (l : ℕ) {K β : ℝ} (hK : 1 ≤ K) (hβ : 0 < β) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (m : ℕ) (x : ℝ), 1 ≤ x →
      (x + K * ((m : ℝ) + 1)) ^ (l * m) ≤
        (B * ((m : ℝ) + 1) ^ 2) ^ (l * m) * Real.exp (β * Real.sqrt x) := by
  let A := 2 * ((l : ℝ) + 1) / β
  have hA : 0 < A := by dsimp [A]; positivity
  let B := A ^ 2 + K
  have hB : 1 ≤ B := hK.trans (le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨B, hB, ?_⟩
  intro m x hx
  let M := (m : ℝ) + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  let y := Real.sqrt x / (A * M)
  have hy : 0 ≤ y := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hA.le hM0.le)
  have hAy : A * M * y = Real.sqrt x := mul_div_cancel₀ _ (mul_pos hA hM0).ne'
  have hroot : Real.sqrt x ≤ (A * M) * Real.exp y := by
    rw [← hAy]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp y]) (mul_nonneg hA.le hM0.le)
  have hx' : x ≤ (A ^ 2 * M ^ 2) * Real.exp (2 * y) := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rw [Real.sq_sqrt hx0, mul_pow, mul_pow, ← Real.exp_nat_mul] at h
    exact h
  have hKM : K * M ≤ (K * M ^ 2) * Real.exp (2 * y) := by
    calc
      K * M ≤ K * M ^ 2 := mul_le_mul_of_nonneg_left
        (by simpa only [sq] using le_mul_of_one_le_right hM0.le hM) (zero_le_one.trans hK)
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hK) (sq_nonneg _))
        (Real.one_le_exp (by positivity))
  have hbase : x + K * M ≤ (B * M ^ 2) * Real.exp (2 * y) := by
    linarith only [add_le_add hx' hKM, show (A ^ 2 * M ^ 2) * Real.exp (2 * y) +
      (K * M ^ 2) * Real.exp (2 * y) = (B * M ^ 2) * Real.exp (2 * y) by dsimp [B]; ring]
  have hindex : ((l * m : ℕ) : ℝ) ≤ ((l : ℝ) + 1) * M := by
    rw [Nat.cast_mul]
    dsimp [M]
    nlinarith only [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) m]
  have he : ((l * m : ℕ) : ℝ) * (2 * y) ≤ β * Real.sqrt x := by
    calc
      _ ≤ (((l : ℝ) + 1) * M) * (2 * y) := mul_le_mul_of_nonneg_right hindex (by positivity)
      _ = β * Real.sqrt x := by
        rw [← hAy]
        dsimp [A]
        field_simp [hβ.ne']
  change (x + K * M) ^ (l * m) ≤ (B * M ^ 2) ^ (l * m) * Real.exp (β * Real.sqrt x)
  calc
    _ ≤ ((B * M ^ 2) * Real.exp (2 * y)) ^ (l * m) :=
      pow_le_pow_left₀ (add_nonneg hx0 (mul_nonneg (zero_le_one.trans hK) hM0.le)) hbase _
    _ = (B * M ^ 2) ^ (l * m) * Real.exp (((l * m : ℕ) : ℝ) * (2 * y)) := by
      rw [mul_pow, Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (pow_nonneg (mul_nonneg (zero_le_one.trans hB) (sq_nonneg _)) _)

end QG.Spectral
