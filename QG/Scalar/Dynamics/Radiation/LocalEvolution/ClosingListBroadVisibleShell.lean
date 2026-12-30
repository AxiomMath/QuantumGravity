import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
import QG.Scalar.Dynamics.Einstein.Opening.OpeningMovingGuard

/-! Visible and soft-leg bounds from the three laboratory shell cuts. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The three laboratory shell cuts bound the total body energy, leave
visible energy at the outer threshold, and keep every leg soft. -/
theorem broad_visible_shell (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ {d B : ℝ}, l^(98/100:ℝ) ≤ d → d ≤ 2*l →
      d/8 ≤ c.mass*B → c.mass*B ≤ 8*d →
      ∀ {n : ℕ} (u : Shell n), (freeTotal c.hbar u).1 ∈ Icc (d-l^(9/10:ℝ)) (d+l^(9/10:ℝ)) →
        (∑ i, if c.hbar*‖u i‖ < (l^2)⁻¹ then c.hbar*‖u i‖ else 0) ≤ 2*l^(9/10:ℝ) →
        (∀ i, c.hbar*‖u i‖ ≤ l^(-(57/100):ℝ)) →
        Body.energy c u ∈ Icc (B/16) (16*B) ∧
          B/32 ≤ rareReturn_outerVisibleEnergy c ((B^3)⁻¹) u ∧
          ∀ i, frequency c (u i) ≤ (Real.sqrt B)⁻¹ := by
  have hm : 0 < c.mass := reached_prefix_mass_pos
  have hm₈ : 0 < 8 * c.mass := mul_pos (by norm_num) hm
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/25)).eventually_ge_atTop 6,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 47/50)).eventually_ge_atTop ((8*c.mass)^3*c.mass),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_ge_atTop (16/c.mass),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/50)).eventually_ge_atTop (1/c.mass)]
    with l hl hGapGain hHiddenGain hScaleGain hLegGain
  intro d B hd₀ hd₁ hB₀ hB₁ n u hEnergy hHidden hLeg
  have hl₀ := zero_lt_one.trans_le hl
  have hd : 0 < d := (Real.rpow_pos_of_pos hl₀ _).trans_le hd₀
  have hB : 0 < B := pos_of_mul_pos_right ((div_pos hd (by norm_num : (0:ℝ) < 8)).trans_le hB₀) hm.le
  have hGap : 0 ≤ l^(9/10:ℝ) := Real.rpow_nonneg hl₀.le _
  have hWindow : 6*l^(9/10:ℝ) ≤ d := calc
    _ ≤ l^(2/25:ℝ) * l^(9/10:ℝ) := mul_le_mul_of_nonneg_right hGapGain hGap
    _ = l^(98/100:ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
    _ ≤ d := hd₀
  have hBody : Body.energy c u ∈ Icc (B/16) (16*B) := by
    rw [reached_prefix_energy_eq] at hEnergy
    exact ⟨(mul_le_mul_iff_right₀ hm).mp (by linarith only [hEnergy.1, hB₁, hWindow, hGap]),
      (mul_le_mul_iff_right₀ hm).mp (by linarith only [hEnergy.2, hB₀, hWindow, hGap])⟩
  have hScale : l^(98/100:ℝ) ≤ (8*c.mass)*B := by linarith only [hd₀, hB₀]
  have hCut : c.mass * (B^3)⁻¹ ≤ (l^2)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos hB 3) (pow_pos hl₀ 2), one_mul]
    apply (mul_le_mul_iff_right₀ (pow_pos hm₈ 3)).1
    calc
      _ = ((8*c.mass)^3*c.mass) * l^2 := by ring
      _ ≤ l^(47/50:ℝ) * l^2 := mul_le_mul_of_nonneg_right hHiddenGain (sq_nonneg _)
      _ = (l^(98/100:ℝ))^3 := by
        rw [← Real.rpow_natCast (l^(98/100:ℝ)) 3, ← Real.rpow_mul hl₀.le,
          ← Real.rpow_natCast l 2, ← Real.rpow_add hl₀]
        norm_num
      _ ≤ ((8*c.mass)*B)^3 := pow_le_pow_left₀ (Real.rpow_nonneg hl₀.le _) hScale 3
      _ = _ := by rw [mul_pow, mul_comm]
  let cut := (B^3)⁻¹
  let hidden := ∑ i, if cut ≤ frequency c (u i) then 0 else c.hbar*‖u i‖
  have hHiddenBound : hidden ≤ 2*l^(9/10:ℝ) := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans hHidden
    by_cases hi : cut ≤ frequency c (u i)
    · rw [ite_eq_left hi]
      split_ifs
      · exact mul_nonneg c.quantum.le (norm_nonneg _)
      · exact le_rfl
    · have hLow : c.hbar*‖u i‖ < (l^2)⁻¹ := by
        rw [← mass_mul_frequency]
        exact (mul_lt_mul_of_pos_left (lt_of_not_ge hi) hm).trans_le hCut
      rw [ite_eq_right hi, ite_eq_left hLow]
  have hSplit : c.mass * rareReturn_outerVisibleEnergy c cut u + hidden = (freeTotal c.hbar u).1 := by
    rw [rareReturn_outerVisibleEnergy, freeTotal_time, Finset.mul_sum]
    dsimp only [hidden]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      split_ifs <;> simp only [mul_zero, zero_add, add_zero, mass_mul_frequency]
  have hVisible : B/32 ≤ rareReturn_outerVisibleEnergy c cut u := by
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [hEnergy.1, hHiddenBound, hSplit, hWindow, hB₁, hGap]
  have hBmax : B ≤ l^(11/10:ℝ) := calc
    _ ≤ (16/c.mass)*l := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hm).2 (by linarith only [hB₁, hd₁])
    _ ≤ l^(1/10:ℝ) * l := mul_le_mul_of_nonneg_right hScaleGain hl₀.le
    _ = l^(11/10:ℝ) := by rw [← Real.rpow_add_one hl₀.ne']; norm_num
  refine ⟨hBody, hVisible, fun i => ?_⟩
  calc
    frequency c (u i) ≤ l^(-(57/100):ℝ)/c.mass := (le_div_iff₀ hm).2 (by
      rw [mul_comm, mass_mul_frequency]
      exact hLeg i)
    _ = (1/c.mass)*l^(-(57/100):ℝ) := by ring
    _ ≤ l^(1/50:ℝ)*l^(-(57/100):ℝ) :=
      mul_le_mul_of_nonneg_right hLegGain (Real.rpow_nonneg hl₀.le _)
    _ = l^(-(11/20):ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
    _ = (Real.sqrt (l^(11/10:ℝ)))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl₀.le, ← Real.rpow_neg hl₀.le]
      norm_num
    _ ≤ (Real.sqrt B)⁻¹ := inv_anti₀ (Real.sqrt_pos.2 hB) (Real.sqrt_le_sqrt hBmax)

end QG.Scalar.Dynamics.Radiation
