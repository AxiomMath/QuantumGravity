import QG.Scalar.Fields.Newton.Cubic.HighOrbitFloor
import QG.Scalar.Dynamics.Einstein.Transport.OrbitIncident

/-! A positive orbit gap gives the active range and its entrance bounds. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson
open Canonical.RadialDelay (Windows)
open Scattering (TrialOnsets)
open QG.Scalar.Dynamics.Einstein (OrbitActiveRange OrbitGap)
open QG.Scalar.Dynamics.Radiation (broadShareStage)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A uniform positive cone gap places the orbit in the active range. -/
theorem high_orbit_gap {c : Constants} {L : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hGap : OrbitGap c x) (W : Windows) :
    OrbitActiveRange c W L x := by
  obtain ⟨η, hη, hGap⟩ := hGap
  let j (n : ℕ) : ℝ := W.stage (L n ^ 5)
  have hStage : Tendsto j atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (W.unbounded.comp ((tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hL))
  have hStageSmall : ∀ᶠ n in atTop, j n ^ (-6 : ℝ) < η :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6)).comp hStage).eventually_lt_const hη
  have hEnergySmall : ∀ᶠ n in atTop, L n ^ (-(1/100) : ℝ) < η :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/100)).comp hL).eventually_lt_const hη
  have hConeSmall : ∀ᶠ n in atTop, L n ^ (-(5/100) : ℝ) < η :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/100)).comp hL).eventually_lt_const hη
  refine ⟨η, hη, ?_⟩
  filter_upwards [hGap, hL.eventually_gt_atTop 0, hStageSmall, hEnergySmall, hConeSmall]
    with n hn hl hStageSmall hEnergySmall hConeSmall
  let y := toEnergy c (x n)
  let e := xNorm 0 y ^ 2
  change η ≤ e - ‖flux y‖ at hn
  change η ≤ e * (1 + j n) ^ 2 ∧ j n ^ (-6 : ℝ) < e ∧
    L n ^ (99/100 : ℝ) ≤ L n * e ∧
    L n ^ (95/100 : ℝ) < L n * e - ‖L n • flux y‖
  have he : η ≤ e := hn.trans (sub_le_self _ (norm_nonneg _))
  have hj : 0 ≤ j n := Nat.cast_nonneg _
  refine ⟨?_, hStageSmall.trans_le he, ?_, ?_⟩
  · have hSquare : (1 : ℝ) ≤ (1 + j n) ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
        (le_add_of_nonneg_right hj) 2
    calc
      η ≤ e := he
      _ = e * 1 := (mul_one e).symm
      _ ≤ e * (1 + j n) ^ 2 := mul_le_mul_of_nonneg_left hSquare (sq_nonneg _)
  · calc
      L n ^ (99/100 : ℝ) = L n ^ (1 : ℝ) * L n ^ (-(1/100) : ℝ) := by
        rw [← Real.rpow_add hl]
        norm_num
      _ = L n * L n ^ (-(1/100) : ℝ) := by rw [Real.rpow_one]
      _ ≤ L n * e := mul_le_mul_of_nonneg_left (hEnergySmall.le.trans he) hl.le
  · rw [norm_smul, Real.norm_of_nonneg hl.le, ← mul_sub]
    calc
      L n ^ (95/100 : ℝ) = L n ^ (1 : ℝ) * L n ^ (-(5/100) : ℝ) := by
        rw [← Real.rpow_add hl]
        norm_num
      _ = L n * L n ^ (-(5/100) : ℝ) := by rw [Real.rpow_one]
      _ < L n * (e - ‖flux y‖) := mul_lt_mul_of_pos_left (hConeSmall.trans_le hn) hl

/-- The share-stage floor and the two clock bounds hold on a common tail of the orbit. -/
theorem high_orbit_entrance {c : Constants} {W : Windows} {L : ℕ → ℝ} {x : ℕ → Amp}
    (hW : TrialOnsets W) (hL : Tendsto L atTop atTop) (hx : OrbitActiveRange c W L x) :
    ∀ᶠ n in atTop,
      let y := toEnergy c (x n)
      let e := xNorm 0 y ^ 2
      (broadShareStage W (L n)) ^ (-6 : ℝ) < e ∧
        L n ^ (99/100 : ℝ) ≤ L n * e ∧
        L n ^ (95/100 : ℝ) < L n * e - ‖L n • flux y‖ := by
  have hFloor := high_orbit_floor hW hL hx
  obtain ⟨_, _, hActive⟩ := hx
  filter_upwards [hFloor, hActive] with n hFloor hActive
  exact ⟨hFloor.1, hFloor.2, hActive.2.2.2⟩

end QG.Scalar.Fields
