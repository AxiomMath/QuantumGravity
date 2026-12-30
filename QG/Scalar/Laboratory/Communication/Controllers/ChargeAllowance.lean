import QG.Scalar.Laboratory.Communication.Controllers.ChargeFit

/-! One small radial allowance for the bare and flagged charge budgets. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open Canonical.Timing (StockBand)

set_option autoImplicit false

private theorem baseMass_le_linear {j : ℕ} (hj : (1 : ℝ) ≤ j) :
    baseMass j ≤ (4780 * 3) * (j : ℝ) := by
  have hBase : 1 ≤ (j : ℝ) + Real.sqrt 2 :=
    hj.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hRoot : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hCarrier : carrier j ≤ (j : ℝ) + 2 := by
    unfold carrier
    calc
      _ ≤ ((j : ℝ) + Real.sqrt 2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
      _ ≤ _ := by rw [Real.rpow_one]; linarith only [hRoot]
  unfold baseMass
  calc
    _ ≤ 4780 * ((j : ℝ) + 2) := mul_le_mul_of_nonneg_left hCarrier (by norm_num)
    _ ≤ _ := by linarith only [hj]

private theorem chargeResidual_le {c : Constants} {j q : ℕ} {K : ℝ}
    (hj : (1 : ℝ) ≤ j) (hq : 2 ≤ q) :
    ((1 + |c.mass * baseMass j|)^2 + 1) * K^2 * (j : ℝ)^(-2 * (q : ℤ)) ≤
      (((1 + c.mass * (4780 * 3))^2 + 1) * K^2) * (j : ℝ)^(-2 : ℤ) := by
  have hMass : 0 ≤ c.mass := Real.sqrt_nonneg _
  have hBase : 0 ≤ baseMass j := by unfold baseMass carrier; positivity
  have hJ : 0 < (j : ℝ) := zero_lt_one.trans_le hj
  let C := 1 + c.mass * (4780 * 3)
  have hLin : 1 + |c.mass * baseMass j| ≤ C * (j : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg hMass hBase)]
    dsimp only [C]
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add hj (mul_le_mul_of_nonneg_left (baseMass_le_linear hj) hMass)
  have hCoeff : (1 + |c.mass * baseMass j|)^2 + 1 ≤ (C^2 + 1) * (j : ℝ)^2 := by
    rw [add_mul, one_mul]
    exact add_le_add ((pow_le_pow_left₀ (by positivity) hLin 2).trans_eq (mul_pow _ _ _))
      (one_le_pow₀ hj)
  calc
    _ ≤ ((C^2 + 1) * (j : ℝ)^2) * K^2 * (j : ℝ)^(-2 * (q : ℤ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _))
        (zpow_nonneg hJ.le _)
    _ = ((C^2 + 1) * K^2) * (j : ℝ)^(2 + -2 * (q : ℤ)) := by
      rw [zpow_add₀ hJ.ne', zpow_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hj (by omega)) (by positivity)

private theorem flag_card : Fintype.card ScalarModel.Lab.Flag = 17 := by
  norm_num [ScalarModel.Lab.Flag, ScalarModel.Lab.Letter, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]

/-- The radial allowance precedes the dyad and pays the same charge
radius for a bare cost and for both branches of every admitted flag. -/
theorem eventually_chargeAllowance {c : Constants} {x : Realized c}
    (q : ℕ) (hq : 2 ≤ q) (K ε : ℝ) (hε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ᶠ j : ℕ in atTop, 2 ≤ j ∧
      ∀ {w : Field x} {ι : Type} {A : OscFrame w ι} {ε₀ : ℝ} (U : StockBand A j ε₀),
        ‖U.kernel‖ ≤ (j : ℝ) →
        costChargeBudget U q 1 D K ≤ (ε/4*c.mass)^2 ∧
        ∀ {β : Type} [Fintype β], Fintype.card β ≤ Fintype.card ScalarModel.Lab.Flag →
          (Fintype.card β : ℝ) *
            (costChargeBudget U q 1 D K + costChargeBudget U q 1 D K) ≤ (ε/4*c.mass)^2 := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let R := (ε/4*c.mass)^2
  have hR : 0 < R := by dsimp only [R]; positivity
  let B := R / 34
  let D := B / 4
  have hB : 0 < B := by dsimp only [B]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  let C := ((1 + c.mass * (4780 * 3))^2 + 1) * K^2
  let g (j : ℕ) := (c.mass * (Real.exp (-physicalS j) + (j : ℝ) / physicalS j))^2 * 4 +
    C * (j : ℝ)^(-2 : ℤ)
  have hS : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hJ : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hE := Real.tendsto_exp_neg_atTop_nhds_zero.comp hS
  have hRatio := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have hRad := (tendsto_zpow_atTop_zero (by norm_num : (-2 : ℤ) < 0)).comp hJ
  have hG : Tendsto g atTop (𝓝 0) := by
    simpa only [g, Function.comp_apply, pow_one, physicalS, add_zero, mul_zero, zero_mul,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((((hE.add hRatio).const_mul c.mass).pow 2).mul_const 4).add (hRad.const_mul C)
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hG.eventually_le_const hD] with j hj hg
  refine ⟨hj, ?_⟩
  intro w ι A ε₀ U hKernel
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hScale : 0 < physicalS j := by unfold physicalS; positivity
  have hClock : (c.mass * (Real.exp (-physicalS j) + ‖U.kernel‖ / physicalS j))^2 ≤
      (c.mass * (Real.exp (-physicalS j) + (j : ℝ) / physicalS j))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right hKernel hScale.le)) hMass.le
  have hBudget : costChargeBudget U q 1 D K ≤ B := by
    unfold costChargeBudget
    rw [one_pow, show (2 * ((1 : ℝ) + 1)) = 4 by norm_num]
    calc
      _ ≤ 2 * (g j + D) := by
        have hRes := chargeResidual_le (c := c) (K := K) hj' hq
        have hFit := mul_le_mul_of_nonneg_right hClock (by norm_num : (0 : ℝ) ≤ 4)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        dsimp only [g, C]
        linarith only [hRes, hFit]
      _ ≤ B := by dsimp only [D] at hg ⊢; linarith only [hg]
  refine ⟨hBudget.trans (show B ≤ R by dsimp only [B]; linarith only [hR]), ?_⟩
  intro β _ hCard
  have hCard' : (Fintype.card β : ℝ) ≤ 17 := by
    exact_mod_cast (hCard.trans_eq flag_card)
  calc
    _ ≤ (Fintype.card β : ℝ) * (B + B) :=
      mul_le_mul_of_nonneg_left (add_le_add hBudget hBudget) (Nat.cast_nonneg _)
    _ ≤ 17 * (B + B) := mul_le_mul_of_nonneg_right hCard' (add_nonneg hB.le hB.le)
    _ = R := by dsimp only [B]; ring

end QG.Scalar.Measurements.Laboratory
