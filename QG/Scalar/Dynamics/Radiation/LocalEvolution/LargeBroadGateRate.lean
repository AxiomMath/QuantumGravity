import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRawPrice
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar rate estimates for the laboratory gate and the subsequent
polynomial loss on ball columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The fast approximation and gate prices give the required inverse
power, while the omitted prefix keeps the separate radius-dependent rate. -/
theorem broad_gate_rate (c : Constants) (p : ℝ) (hp : 0 < p) :
    ∃ m : ℕ, ∀ᶠ l : ℝ in atTop, ∀ {d R D : ℝ},
      l^(99/100 : ℝ) ≤ d → 1 ≤ R → 0 ≤ D →
      let ρ := l^(-(p+45))*D
      4*(d^m)⁻¹*D + 2*ρ + (4*ρ + |(-1/c.hbar : ℝ)| *
        (7*(2*ρ+2*broadPrune l R*D) + l^41*ρ)) ≤
        (l^(-p)+(if R = 1 then 0 else l^(-95/100 : ℝ)*R^(3/2 : ℝ)))*D := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2*(p+1))
  have hm' : p+1 ≤ (99/100 : ℝ)*(m : ℝ) := by linarith only [hp, hm]
  let κ := |(-1/c.hbar : ℝ)|
  have hκ : 0 ≤ κ := abs_nonneg _
  refine ⟨m, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (10+15*κ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/50)).eventually_ge_atTop (14*κ)]
    with l hl hLarge hPruneGain
  intro d R D hd hR hD ρ
  have hl₀ := zero_lt_one.trans_le hl
  let r := l^(-(p+45))
  let tail := l^(-(p+1))
  let prune := if R = 1 then 0 else l^(-95/100 : ℝ)*R^(3/2 : ℝ)
  have hInv : (d^m)⁻¹ ≤ tail := calc
    _ ≤ ((l^(99/100 : ℝ))^m)⁻¹ :=
      inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hl₀ _) _) (pow_le_pow_left₀ (by positivity) hd m)
    _ = l^(-((99/100 : ℝ)*(m : ℝ))) := by
      rw [← Real.rpow_mul_natCast hl₀.le, Real.rpow_neg hl₀.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hm')
  have hr : r ≤ tail := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hr41 : l^41*r ≤ tail := calc
    _ = l^(-(p+4)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast l 41, ← Real.rpow_add hl₀]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hBase : 4*(d^m)⁻¹+6*r+κ*(14*r+l^41*r) ≤ l^(-p) := calc
    _ ≤ 4*tail+6*tail+κ*(14*tail+tail) := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hInv (by norm_num))
        (mul_le_mul_of_nonneg_left hr (by norm_num)))
      (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num)) hr41) hκ)
    _ = (10+15*κ)*tail := by ring
    _ ≤ l*tail := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hl₀.le _)
    _ = l^(-p) := by
      dsimp only [tail]
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hl₀]
      congr 1
      ring
  have hPrune : (14*κ)*broadPrune l R ≤ prune := by
    by_cases h : R = 1
    · simp only [broadPrune, prune, ite_eq_left h, mul_zero, le_refl]
    · simp only [broadPrune, prune, ite_eq_right h]
      calc
        _ = ((14*κ)*l^(-97/100 : ℝ))*R^(3/2 : ℝ) := by ring
        _ ≤ (l^(1/50 : ℝ)*l^(-97/100 : ℝ))*R^(3/2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hPruneGain (Real.rpow_nonneg hl₀.le _))
            (Real.rpow_nonneg (zero_le_one.trans hR) _)
        _ = _ := by rw [← Real.rpow_add hl₀]; norm_num
  calc
    _ = (4*(d^m)⁻¹+6*r+κ*(14*r+l^41*r)+(14*κ)*broadPrune l R)*D := by
      dsimp only [ρ, r, κ]
      ring
    _ ≤ (l^(-p)+prune)*D := mul_le_mul_of_nonneg_right (add_le_add hBase hPrune) hD

/-- The two gate prices and the column norm loss fit in the prescribed
ball rate for every radius at least one. -/
theorem broad_gate_ball (c : Constants) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ l : ℝ in atTop, ∀ {R D : ℝ}, 1 ≤ R → 0 ≤ D →
      let D' := l^(ξ/2)*D
      let E := |(-1/c.hbar : ℝ)| *(2*(l^(-93/100 : ℝ)*R^(3/2 : ℝ)*D'))
      (l^(-(2 : ℝ))+(if R = 1 then 0 else l^(-95/100 : ℝ)*R^(3/2 : ℝ)))*D' + 2*E ≤
        l^(-93/100+ξ : ℝ)*R^(3/2 : ℝ)*D := by
  let κ := |(-1/c.hbar : ℝ)|
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (half_pos hξ)).eventually_ge_atTop (2+4*κ)] with l hl hLarge
  intro R D hR hD D' E
  have hl₀ := zero_lt_one.trans_le hl
  let T := l^(-93/100 : ℝ)*R^(3/2 : ℝ)
  let prune := if R = 1 then 0 else l^(-95/100 : ℝ)*R^(3/2 : ℝ)
  have hT : 0 ≤ T := mul_nonneg (Real.rpow_nonneg hl₀.le _) (Real.rpow_nonneg (zero_le_one.trans hR) _)
  have hD' : 0 ≤ D' := mul_nonneg (Real.rpow_nonneg hl₀.le _) hD
  have hBase : l^(-(2 : ℝ)) ≤ T := calc
    _ ≤ l^(-93/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ ≤ _ := le_mul_of_one_le_right (Real.rpow_nonneg hl₀.le _) (Real.one_le_rpow hR (by norm_num))
  have hPrune : prune ≤ T := by
    by_cases h : R = 1
    · simpa only [prune, ite_eq_left h] using hT
    · simp only [prune, ite_eq_right h]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
        (Real.rpow_nonneg (zero_le_one.trans hR) _)
  calc
    _ = (l^(-(2 : ℝ))+prune+4*κ*T)*D' := by dsimp only [E, κ, T, prune]; ring
    _ ≤ (T+T+4*κ*T)*D' :=
      mul_le_mul_of_nonneg_right (add_le_add (add_le_add hBase hPrune) le_rfl) hD'
    _ = ((2+4*κ)*T)*D' := by ring
    _ ≤ (l^(ξ/2)*T)*D' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge hT) hD'
    _ = (l^(-93/100 : ℝ)*l^(ξ/2)*l^(ξ/2))*R^(3/2 : ℝ)*D := by
      dsimp only [T, D']
      ring
    _ = _ := by
      rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀,
        show (-93/100 : ℝ)+ξ/2+ξ/2 = -93/100+ξ by ring]

end QG.Scalar.Dynamics.Radiation
