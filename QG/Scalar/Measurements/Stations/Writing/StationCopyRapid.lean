import QG.ScalarModel.Processes

/-! A rapid error envelope for all command lists with a fixed polynomial budget. -/

noncomputable section

open Filter QG.ScalarModel
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- One rapid envelope controls the full equipment comparison for every
command family and time satisfying the common budget. -/
theorem stationCopyRapid {R : ℝ} (hR : 0 < R) (d : ℕ) {ε : ℕ → ℝ}
    (hε : ∀ N, 0 < ε N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) ε) :
    ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {α : Type} [Fintype α] (B D : α → ℝ),
      (∀ i, 0 ≤ B i) → (∀ i, 0 ≤ D i) →
      (∑ i, (B i + D i)) ≤ R*(N:ℝ)^d →
      ∀ t : ℝ, 0 ≤ t → t ≤ R →
      2*(t*(∑ i, 4*ε N*(2*B i+D i))*(1+t*∑ i, D i)) ≤ δ N := by
  let C : ℝ := 16*R^2*(1+R^2)
  let δ (N : ℕ) : ℝ := C * ε N * max 1 ((N:ℝ)^(2*d))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hδ (N : ℕ) : 0 < δ N :=
    mul_pos (mul_pos hC (hε N)) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro p hp
    let q : ℕ := 2*d
    obtain ⟨A, hA, hDecay⟩ := hr (p + (q:ℝ)) (by positivity)
    refine ⟨C*A, mul_pos hC hA, ?_⟩
    filter_upwards [hDecay, eventually_ge_atTop (1 : ℕ)] with N hSmall hN
    have hOne : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hPos := zero_lt_one.trans_le hOne
    have hExponent : (N:ℝ)^(-(p + (q:ℝ))) * (N:ℝ)^q = (N:ℝ)^(-p) := by
      rw [← Real.rpow_natCast (N:ℝ) q, ← Real.rpow_add hPos]
      congr 1
      ring
    rw [abs_of_pos (hε N), abs_of_nonneg (Real.rpow_nonneg hPos.le _)] at hSmall
    rw [abs_of_pos (hδ N), abs_of_nonneg (Real.rpow_nonneg hPos.le _)]
    change C * ε N * max 1 ((N:ℝ)^q) ≤ _
    rw [max_eq_right (one_le_pow₀ hOne)]
    calc
      _ ≤ C * (A * (N:ℝ)^(-(p + (q:ℝ)))) * (N:ℝ)^q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall hC.le)
          (pow_nonneg hPos.le _)
      _ = (C*A) * ((N:ℝ)^(-(p + (q:ℝ))) * (N:ℝ)^q) := by ring
      _ = _ := by rw [hExponent]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    intro α _ B D hB hD hBudget t ht htR
    let r : ℝ := (N:ℝ)^d
    have hrOne : 1 ≤ r := one_le_pow₀ (Nat.one_le_cast.mpr hN)
    have hr₀ := zero_le_one.trans hrOne
    have hε₀ := (hε N).le
    have hDsum₀ : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD i
    have hDsum : (∑ i, D i) ≤ R*r :=
      (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (hB i)).trans hBudget
    have hWeighted₀ : 0 ≤ ∑ i, 4*ε N*(2*B i+D i) := by
      apply Finset.sum_nonneg
      intro i _
      have hb := hB i
      have hd := hD i
      positivity
    have hWeighted : (∑ i, 4*ε N*(2*B i+D i)) ≤ 8*ε N*(R*r) := by
      calc
        _ ≤ ∑ i, (8*ε N)*(B i+D i) := by
          apply Finset.sum_le_sum
          intro i _
          calc
            _ ≤ (4*ε N)*(2*(B i+D i)) :=
              mul_le_mul_of_nonneg_left (by linarith [hD i]) (by positivity)
            _ = _ := by ring
        _ = (8*ε N)*(∑ i, (B i+D i)) := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by positivity)
    have hGrowth : 1+t*(∑ i, D i) ≤ (1+R^2)*r := by
      calc
        _ ≤ 1 + R*(R*r) := add_le_add le_rfl (mul_le_mul htR hDsum hDsum₀ hR.le)
        _ ≤ r + R*(R*r) := add_le_add hrOne le_rfl
        _ = _ := by ring
    have hSquare : (N:ℝ)^(2*d) = r^2 := by
      dsimp only [r]
      rw [mul_comm 2 d, pow_mul]
    calc
      _ ≤ 2*((R*(8*ε N*(R*r)))*((1+R^2)*r)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul htR hWeighted hWeighted₀ hR.le) hGrowth
            (by positivity) (by positivity)) zero_le_two
      _ = δ N := by
        rw [show δ N = C*ε N*max 1 ((N:ℝ)^(2*d)) from rfl,
          hSquare, max_eq_right (one_le_pow₀ hrOne)]
        dsimp only [C]
        ring

end QG.Scalar.Measurements.Stations
