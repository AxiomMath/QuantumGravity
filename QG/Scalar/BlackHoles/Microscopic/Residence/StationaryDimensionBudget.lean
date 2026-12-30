import QG.Scalar.BlackHoles.Microscopic.Residence.CommonStationarySelection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual stationary dimensions pay polynomial simultaneous test
budgets whenever the retained physical charge has a positive power floor. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

namespace QG.Scalar.Microscopic

/-- The dimension is the floor of the exponential of the actual level
price squared. On levels bounded below by `a * r^α`, that same integer
uniformly dominates every fixed polynomial test budget. -/
theorem eventually_stationaryDimension_polynomial {ρ a α K p : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hα : 0 < α) (hK : 0 ≤ K) (hp : 0 ≤ p) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ (d : Mesh s) (m : ℕ),
    ρ ≤ d.rate → a * r j ^ α ≤ mass s m →
      (2 : ℝ) ≤ dimension d m ∧ K * r j ^ p ≤ dimension d m := by
  let c := ρ * a ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hp₁ : 0 < p + 1 := by linarith
  have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog := ht.eventually ((isLittleO_log_rpow_atTop hα).bound
    (show 0 < c / (2 * (p + 1)) by positivity))
  have hbig := ((tendsto_rpow_atTop hα).comp ht).eventually_ge_atTop
    (2 * Real.log (K + 3) / c)
  filter_upwards [hlog, hbig] with j hlog hbig s hs d m hrate hmass
  have hr : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hr₀ : 0 < r j := zero_lt_one.trans_le hr
  let D := r j ^ α
  have hD : 1 ≤ D := Real.one_le_rpow hr hα.le
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hE : 0 ≤ mass s m := (mul_nonneg ha.le hD₀).trans hmass
  have hl : p * Real.log (r j) ≤ c * D / 2 := by
    change ‖Real.log (r j)‖ ≤ c / (2 * (p + 1)) * ‖D‖ at hlog
    rw [Real.norm_of_nonneg (Real.log_nonneg hr), Real.norm_of_nonneg hD₀] at hlog
    have hp' := mul_le_mul_of_nonneg_right hlog hp₁.le
    have hp'' : (c / (2 * (p + 1)) * D) * (p + 1) = c * D / 2 := by field_simp
    rw [hp''] at hp'
    nlinarith only [hp', Real.log_nonneg hr]
  have hlogK : Real.log (K + 3) ≤ c * D / 2 := by
    change 2 * Real.log (K + 3) / c ≤ D at hbig
    have h := (div_le_iff₀ hc).mp hbig
    linarith only [h]
  have hexp : c * D ≤ d.rate * mass s m ^ 2 := calc
    c * D ≤ c * D ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hD, mul_nonneg hD₀ (sub_nonneg.mpr hD)]) hc.le
    _ = ρ * (a * D) ^ 2 := by dsimp [c]; ring
    _ ≤ ρ * mass s m ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha.le hD₀) hmass 2) hρ.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hrate (sq_nonneg _)
  have hk₀ : 0 < K + 3 := by linarith
  have hl' : (K + 3) * r j ^ p ≤ Real.exp (d.rate * mass s m ^ 2) := by
    have h := Real.exp_le_exp.mpr ((show Real.log (K + 3) + p * Real.log (r j) ≤ c * D by linarith only [hl, hlogK]).trans hexp)
    rw [Real.exp_add, Real.exp_log hk₀, mul_comm p, ← Real.rpow_def_of_pos hr₀] at h
    exact h
  have hfloor := Nat.lt_floor_add_one (Real.exp (d.rate * mass s m ^ 2))
  change Real.exp (d.rate * mass s m ^ 2) < (dimension d m : ℝ) + 1 at hfloor
  have hpow : 1 ≤ r j ^ p := Real.one_le_rpow hr hp
  have hlarge := le_mul_of_one_le_right hk₀.le hpow
  constructor <;> nlinarith only [hpow, hl', hfloor, hlarge, hK]

/-- The quantitative budget of the strict nonterminal test follows
uniformly on the retained levels from a fixed polynomial number of steps
and child words and a fixed inverse-power lower bound on the slack. -/
theorem eventually_stationaryNonterminal_budget {ρ a α p b q : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hα : 0 < α) (hp : 0 ≤ p) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (C k : ℕ) : ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ (d : Mesh s) (l N B : ℕ)
    (Δ : ℝ), ρ ≤ d.rate → a * r j ^ α ≤ mass s l →
    (N : ℝ) ≤ r j ^ p → (B : ℝ) ≤ r j ^ b → r j ^ (-q) ≤ Δ →
      (2 : ℝ) ≤ dimension d l ∧ 0 < Δ ∧
      (N : ℝ) ^ 2 * (2 * B) * r j ^ (C + k + 2) ≤ (dimension d l : ℝ) * Δ ^ 2 := by
  filter_upwards [eventually_stationaryDimension_polynomial (K := 2)
    (p := 2 * p + b + ((C + k + 2 : ℕ) : ℝ) + 2*q) hρ ha hα (by norm_num) (by positivity)]
    with j hj s hs d l N B Δ hrate hl hN hB hΔ
  have hr : 0 < r j := by unfold r; positivity
  have hΔ₀ := (Real.rpow_pos_of_pos hr (-q)).trans_le hΔ
  obtain ⟨hd, hbudget⟩ := hj s hs d l hrate hl
  refine ⟨hd, hΔ₀, ?_⟩
  have hN' := pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2
  have hB' := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2)
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hN' hB' (by positivity) (by positivity))
    (show 0 ≤ r j ^ (C+k+2) by positivity)
  apply hmul.trans
  have he : (r j ^ p) ^ (2 : ℕ) * (2 * r j ^ b) * r j ^ (C + k + 2) =
      (2 * r j ^ (2 * p + b + ((C + k + 2 : ℕ) : ℝ) + 2*q)) * (r j ^ (-q)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast (r j ^ p) 2, ← Real.rpow_mul hr.le,
      ← Real.rpow_natCast (r j ^ (-q)) 2, ← Real.rpow_mul hr.le]
    norm_num only [Nat.cast_ofNat]
    have hleft : (r j ^ (p * 2)) * (2 * r j ^ b) * r j ^ (C + k + 2) =
        2 * r j ^ (p * 2 + b + ((C+k+2 : ℕ) : ℝ)) := by
      rw [Real.rpow_add hr, Real.rpow_add hr, Real.rpow_natCast]
      ring
    rw [hleft, mul_assoc 2, ← Real.rpow_add hr, show
      (2*p + b + ((C+k+2 : ℕ) : ℝ) + 2*q) + (-q)*2 = p*2+b+((C+k+2 : ℕ) : ℝ) by ring]
  rw [he]
  exact mul_le_mul hbudget (pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) hΔ 2)
    (sq_nonneg _) (Nat.cast_nonneg _)

end QG.Scalar.Microscopic
