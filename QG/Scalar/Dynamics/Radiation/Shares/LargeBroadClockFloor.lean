import QG.Scalar.Dynamics.Radiation.Shares.BroadShareStage
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius

/-! Stage comparison and clock floors at the higher radial wait. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open private broad_share_stage_power from QG.Scalar.Dynamics.Radiation.Shares.BroadShareStage

set_option autoImplicit false

/-- The stage at the opening radius is controlled by the stage of the share. -/
theorem broad_clock_stage {W : Windows} (hW : TrialOnsets W) :
    ∀ᶠ l : ℝ in atTop, 1 + (W.stage (l^5) : ℝ) ≤ 2 * broadShareStage W l := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (broad_share_stage_top W).eventually_ge_atTop 3,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 98/100)).eventually
      (broad_share_stage_power hW)] with l hl hs hp
  have hPow : l^5 ≤ (l^(98/100:ℝ))^33 := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hl), ← Real.rpow_natCast l 5]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hStage : (W.stage (l^5):ℝ) ≤ broadShareStage W l + 2 := by
    unfold broadShareStage
    exact_mod_cast (W.increasing hPow).trans hp
  linarith

/-- A scaled positive lower bound supplies both the inverse-stage and
the laboratory clock floors. -/
theorem broad_clock_floor {W : Windows} (hW : TrialOnsets W) {L e : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ᶠ n in atTop, ε ≤ e n * (1+(W.stage (L n^5):ℝ))^2) :
    ∀ᶠ n in atTop, (broadShareStage W (L n))^(-6:ℝ) < e n ∧
      (L n)^(99/100:ℝ) ≤ L n * e n := by
  let s (n : ℕ) := broadShareStage W (L n)
  have hStage : Tendsto s atTop atTop := (broad_share_stage_top W).comp hL
  have hStagePower : Tendsto (fun n => (s n)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp hStage
  have hScalePower : Tendsto (fun n => (L n)^(1/200:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).comp hL
  filter_upwards [he, hL.eventually (broad_clock_stage hW), hL.eventually_ge_atTop 1,
    hStage.eventually_ge_atTop 1, hStagePower.eventually_gt_atTop (4/ε),
    opening_radius_slow W (ρ := 1) zero_lt_one hL (1/800) (by norm_num),
    hScalePower.eventually_ge_atTop (1/ε)]
    with n he hCompare hl hs hsLarge hSlow hlLarge
  let A : ℝ := 1 + (W.stage (L n^5) : ℝ)
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
  have hs₀ : 0 < s n := zero_lt_one.trans_le hs
  have hl₀ : 0 < L n := zero_lt_one.trans_le hl
  have hLower : ε / A^2 ≤ e n := (div_le_iff₀ (pow_pos hA 2)).2 he
  refine ⟨lt_of_lt_of_le ?_ hLower, ?_⟩
  · apply (lt_div_iff₀ (pow_pos hA 2)).2
    calc
      _ ≤ (s n)^(-6:ℝ) * (2 * s n)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hCompare 2)
          (Real.rpow_nonneg hs₀.le _)
      _ = 4 / (s n)^4 := by
        rw [Real.rpow_neg hs₀.le, show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hs₀.ne']
        ring
      _ < ε := (div_lt_iff₀ (pow_pos hs₀ 4)).2 (by
        simpa only [mul_comm ε] using (div_lt_iff₀ hε).1 hsLarge)
  · have hRadius := opening_radius_pos W zero_lt_one (L n)
    rw [abs_of_pos (inv_pos.mpr hRadius), zero_add] at hSlow
    have hSmall : A^2 ≤ (L n)^(1/200:ℝ) := calc
      _ = ((openingRadius W 1 (L n))⁻¹)^4 := by
        change A^2 = ((1 / Real.sqrt A)⁻¹)^4
        rw [one_div, inv_inv, show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hA.le]
      _ ≤ ((L n)^(1/800:ℝ))^4 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hSlow _
      _ = _ := by rw [← Real.rpow_mul_natCast hl₀.le]; norm_num
    have hAbsorb : 1 ≤ ε * (L n)^(1/200:ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).1 hlLarge
    have hLower' : (L n)^(-1/100:ℝ) ≤ e n := by
      refine le_trans ?_ hLower
      apply (le_div_iff₀ (pow_pos hA 2)).2
      calc
        _ ≤ (L n)^(-1/100:ℝ) * (L n)^(1/200:ℝ) :=
          mul_le_mul_of_nonneg_left hSmall (Real.rpow_nonneg hl₀.le _)
        _ = ((L n)^(1/200:ℝ))⁻¹ := by
          rw [← Real.rpow_add hl₀, show (-1/100:ℝ) + 1/200 = -(1/200) by norm_num,
            Real.rpow_neg hl₀.le]
        _ ≤ ε := by
          rw [← one_div]
          exact (div_le_iff₀ (Real.rpow_pos_of_pos hl₀ _)).2 hAbsorb
    calc
      _ = (L n)^(1:ℝ) * (L n)^(-1/100:ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
      _ ≤ _ := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hLower' hl₀.le

end QG.Scalar.Dynamics.Radiation
