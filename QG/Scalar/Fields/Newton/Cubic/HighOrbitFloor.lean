import QG.Scalar.Fields.Newton.Evolution.HighNearScale
import QG.Scalar.Dynamics.Einstein.Transport.OrbitRanges

/-! The share-stage energy floor for a bounded active orbit. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson
open Canonical.RadialDelay (Windows)
open Scattering (TrialOnsets)
open QG.Scalar.Dynamics.Einstein (OrbitActiveRange)
open QG.Scalar.Dynamics.Radiation (broadShareStage broad_share_stage_top)
open private high_near_stage_power from QG.Scalar.Fields.Newton.Evolution.HighNearScale

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The active orbit pays the share-stage floor as well as its original clock floor. -/
theorem high_orbit_floor {c : Constants} {W : Windows} {L : ℕ → ℝ} {x : ℕ → Amp}
    (hW : TrialOnsets W) (hL : Tendsto L atTop atTop) (hx : OrbitActiveRange c W L x) :
    ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e := by
  obtain ⟨ε, hε, hActive⟩ := hx
  let S (n : ℕ) := broadShareStage W (L n)
  have hSTop : Tendsto S atTop atTop := (broad_share_stage_top W).comp hL
  have hRadius := (tendsto_rpow_atTop (show (0:ℝ) < 98/100 by norm_num)).comp hL
  filter_upwards [hActive, hL.eventually_ge_atTop 1, hRadius.eventually (high_near_stage_power hW),
    hSTop.eventually_ge_atTop 2, hSTop.eventually_gt_atTop (4/ε)]
    with n hn hl hNear hs hLarge
  intro e
  let j : ℝ := W.stage (L n^5)
  have hs₁ : 1 ≤ S n := (by norm_num : (1:ℝ) ≤ 2).trans hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hStage : j ≤ S n + 1 := by
    have hPow : L n^5 ≤ (L n^(98/100:ℝ))^33 := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hl), ← Real.rpow_natCast (L n) 5]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    dsimp only [j, S, broadShareStage]
    exact_mod_cast (W.increasing hPow).trans hNear
  have hUpper : 1+j ≤ 2*S n := by linarith only [hs, hStage]
  have hPay : ε ≤ e * (2*S n)^2 :=
    hn.1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+j) hUpper 2)
      (sq_nonneg (xNorm 0 (toEnergy c (x n)))))
  have hPower : 4 < ε * (S n)^4 := calc
    _ < (S n) * ε := (div_lt_iff₀ hε).mp hLarge
    _ = ε * (S n) := mul_comm _ _
    _ ≤ ε * (S n)^4 := mul_le_mul_of_nonneg_left
      ((pow_one (S n)).symm.trans_le (pow_le_pow_right₀ hs₁ (by decide : (1:ℕ) ≤ 4))) hε.le
  have hStrict : (S n)^(-6:ℝ) * (2*S n)^2 < ε := calc
    _ = 4/(S n)^4 := by
      rw [Real.rpow_neg hs₀.le, show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hs₀.ne']
      ring
    _ < ε := (div_lt_iff₀ (pow_pos hs₀ 4)).mpr hPower
  change (S n)^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e
  exact ⟨lt_of_mul_lt_mul_right (hStrict.trans_le hPay) (sq_nonneg (2*S n)), hn.2.2.1⟩

end QG.Scalar.Fields
