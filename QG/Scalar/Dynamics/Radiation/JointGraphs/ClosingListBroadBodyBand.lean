import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Body energy and visible energy bounds in the enlarged colour band. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields QG.Scalar.Laboratory
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The visible and hidden frequencies partition the laboratory energy. -/
theorem broad_hidden_cut (c : Constants) {n : ℕ} (u : Shell n) {B : ℝ} :
    c.mass * rareReturn_outerVisibleEnergy c B u +
      (∑ i, if frequency c (u i) < B then c.hbar*‖u i‖ else 0) =
        (freeTotal c.hbar u).1 := by
  rw [rareReturn_outerVisibleEnergy, freeTotal_time, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : frequency c (u i) < B
    · simp only [ite_eq_left hi, ite_eq_right (not_le_of_gt hi), mul_zero, zero_add]
    · simp only [ite_eq_right hi, ite_eq_left (le_of_not_gt hi), add_zero, mass_mul_frequency]

/-- The cut and band estimates are uniform in the shell size and throughout
the prescribed laboratory range. -/
theorem broad_body_band (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ {d B : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l →
      d/8 ≤ c.mass*B → c.mass*B ≤ 8*d →
      c.mass*(B^3)⁻¹ ≤ (l^2)⁻¹ ∧
      (∀ p : Space3, c.hbar*‖p‖ ≤ l^(-(53/100):ℝ) → frequency c p ≤ (Real.sqrt B)⁻¹) ∧
      ∀ {n : ℕ} (u : Shell n), (freeTotal c.hbar u).1 ∈ newtonColourBand d 4 →
        Body.energy c u ∈ Icc (B/16) (16*B) ∧
        ((∑ i, if c.hbar*‖u i‖ < (l^2)⁻¹ then c.hbar*‖u i‖ else 0) ≤ d/100 →
          d/(2*c.mass) ≤ rareReturn_outerVisibleEnergy c ((B^3)⁻¹) u) ∧
        (d/(2*c.mass) ≤ rareReturn_outerVisibleEnergy c ((B^3)⁻¹) u →
          B/32 ≤ rareReturn_outerVisibleEnergy c ((B^3)⁻¹) u) := by
  have hm : 0 < c.mass := reached_prefix_mass_pos
  have hm₃₂ : 0 < 32*c.mass := mul_pos (by norm_num) hm
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 97/100)).eventually_ge_atTop ((32*c.mass)^3*c.mass),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/25)).eventually_ge_atTop (16/c.mass),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually_ge_atTop (1/c.mass)]
    with l hl hHiddenGain hScaleGain hLegGain
  intro d B hd₀ hd₁ hB₀ hB₁
  have hl₀ := zero_lt_one.trans_le hl
  have hd : 0 < d := (div_pos (Real.rpow_pos_of_pos hl₀ _) (by norm_num)).trans_le hd₀
  have hB : 0 < B := pos_of_mul_pos_right ((div_pos hd (by norm_num : (0:ℝ) < 8)).trans_le hB₀) hm.le
  have hScale : l^(99/100:ℝ) ≤ (32*c.mass)*B := by linarith only [hd₀, hB₀]
  have hCut : c.mass * (B^3)⁻¹ ≤ (l^2)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos hB 3) (pow_pos hl₀ 2), one_mul]
    apply (mul_le_mul_iff_right₀ (pow_pos hm₃₂ 3)).1
    calc
      _ = ((32*c.mass)^3*c.mass) * l^2 := by ring
      _ ≤ l^(97/100:ℝ) * l^2 := mul_le_mul_of_nonneg_right hHiddenGain (sq_nonneg _)
      _ = (l^(99/100:ℝ))^3 := by
        rw [← Real.rpow_natCast (l^(99/100:ℝ)) 3, ← Real.rpow_mul hl₀.le,
          ← Real.rpow_natCast l 2, ← Real.rpow_add hl₀]
        norm_num
      _ ≤ ((32*c.mass)*B)^3 := pow_le_pow_left₀ (Real.rpow_nonneg hl₀.le _) hScale 3
      _ = _ := by rw [mul_pow, mul_comm]
  have hBmax : B ≤ l^(26/25:ℝ) := calc
    _ ≤ (16/c.mass)*l := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hm).2 (by linarith only [hB₁, hd₁])
    _ ≤ l^(1/25:ℝ) * l := mul_le_mul_of_nonneg_right hScaleGain hl₀.le
    _ = l^(26/25:ℝ) := by rw [← Real.rpow_add_one hl₀.ne']; norm_num
  refine ⟨hCut, ?_, ?_⟩
  · intro p hLeg
    calc
      frequency c p ≤ l^(-(53/100):ℝ)/c.mass := (le_div_iff₀ hm).2 (by
        rw [mul_comm, mass_mul_frequency]
        exact hLeg)
      _ = (1/c.mass)*l^(-(53/100):ℝ) := by ring
      _ ≤ l^(1/100:ℝ)*l^(-(53/100):ℝ) :=
        mul_le_mul_of_nonneg_right hLegGain (Real.rpow_nonneg hl₀.le _)
      _ = l^(-(13/25):ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
      _ = (Real.sqrt (l^(26/25:ℝ)))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl₀.le, ← Real.rpow_neg hl₀.le]
        norm_num
      _ ≤ (Real.sqrt B)⁻¹ := inv_anti₀ (Real.sqrt_pos.2 hB) (Real.sqrt_le_sqrt hBmax)
  · intro n u hEnergy
    change d - 4*(d/1000) ≤ (freeTotal c.hbar u).1 ∧
      (freeTotal c.hbar u).1 ≤ d + 4*(d/1000) at hEnergy
    have hBody : Body.energy c u ∈ Icc (B/16) (16*B) := by
      rw [reached_prefix_energy_eq] at hEnergy
      exact ⟨(mul_le_mul_iff_right₀ hm).mp (by linarith only [hEnergy.1, hB₁, hd.le]),
        (mul_le_mul_iff_right₀ hm).mp (by linarith only [hEnergy.2, hB₀, hd.le])⟩
    refine ⟨hBody, ?_, ?_⟩
    · intro hHidden
      have hHiddenBound :
          (∑ i, if frequency c (u i) < (B^3)⁻¹ then c.hbar*‖u i‖ else 0) ≤ d/100 := by
        refine (Finset.sum_le_sum fun i _ => ?_).trans hHidden
        by_cases hi : frequency c (u i) < (B^3)⁻¹
        · have hLow : c.hbar*‖u i‖ < (l^2)⁻¹ := by
            rw [← mass_mul_frequency]
            exact (mul_lt_mul_of_pos_left hi hm).trans_le hCut
          rw [ite_eq_left hi, ite_eq_left hLow]
        · rw [ite_eq_right hi]
          split_ifs
          · exact mul_nonneg c.quantum.le (norm_nonneg _)
          · exact le_rfl
      have hSplit := broad_hidden_cut c u (B := (B^3)⁻¹)
      apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hm)).mpr
      linarith only [hEnergy.1, hHiddenBound, hSplit, hd.le]
    · intro hVisible
      have hFloor : B/32 ≤ d/(2*c.mass) := by
        apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hm)).mpr
        linarith only [hB₁, hd.le]
      exact hFloor.trans hVisible

end QG.Scalar.Dynamics.Radiation
