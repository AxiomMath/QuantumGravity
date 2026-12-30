import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedEnergy
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryTT

/-! Original price comparison for retained rows on the same shell and spins. -/

noncomputable section

namespace QG.Scalar.Fields

open Set ScalarModel ScalarModel.BH Boson
open QG.Scalar.Dynamics.Radiation (impulse_ttWindow_comparable)
open private freeTotal_eq_mass_mul mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private retained_test_group_energy from QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedEnergy
open private ttWindow from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private maxTT_mono maxTT_common_frequency
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTTRetained
open private retained_impulse_lower_tt from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftRetainedUnitaryTT

set_option autoImplicit false

/-- Two retained rows on the same shell and spins have uniformly comparable
original prices. The factor depends only on the enclosure constant. -/
theorem response_retained_ratio {C : ℝ} (hC : 1 ≤ C) :
    ∃ D ≥ (1 : ℝ), ∀ {c : Constants} {R₀ : ℝ}, Real.exp 1 ≤ R₀ →
      ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop))
        {i j : ResponseRetainedRow} {n : ℕ} {k : Shell n} {spin : Spins n},
      responseRetainedTest c C R₀ patch i k spin →
      responseRetainedTest c C R₀ patch j k spin →
      r j.2.1 ≤ D * r i.2.1 := by
  have hCpos := zero_lt_one.trans_le hC
  obtain ⟨R₁, _, hAbove⟩ := retained_impulse_lower_tt (b := 0) hCpos
  let K : ℝ := max (C^2) (2 * C^(5/3 : ℝ) + 16*C + 1)
  let E := (C^2 * K)^(3/5 : ℝ)
  let D := max (max 1 E) (max (C^4) R₁)
  have hD₁ : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hDE : E ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hDC : C^4 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDR : R₁ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, hD₁, ?_⟩
  intro c R₀ hR₀ patch i j n k spin hiTest hjTest
  let a := r i.2.1
  let b := r j.2.1
  let di : ℝ := 2 ^ i.2.2
  let dj : ℝ := 2 ^ j.2.2
  change b ≤ D * a
  have haExp : Real.exp 1 ≤ a := hR₀.trans hiTest.1
  have hbExp : Real.exp 1 ≤ b := hR₀.trans hjTest.1
  have ha₁ : 1 ≤ a := by
    rw [← Real.exp_zero]
    exact (Real.exp_le_exp.mpr (by norm_num)).trans haExp
  have ha₀ : 0 ≤ a := zero_le_one.trans ha₁
  have hb₀ : 0 ≤ b := (Real.exp_pos _).le.trans hbExp
  by_cases hj : j.1 = 2
  · simp only [responseRetainedTest, hj, ite_true] at hjTest
    obtain ⟨_, _, _, _, _, _, hjTT, _⟩ := hjTest
    by_cases hi : i.1 = 2
    · simp only [responseRetainedTest, hi, ite_true] at hiTest
      obtain ⟨_, _, _, _, _, _, hiTT, _⟩ := hiTest
      obtain ⟨e, heI, heJ⟩ := maxTT_common_frequency hiTT hjTT
      exact (impulse_ttWindow_comparable hC haExp hbExp heI heJ).2.trans
        (mul_le_mul_of_nonneg_right hDC ha₀)
    · by_cases hbR : R₁ ≤ b
      · by_cases hab : a ≤ b
        · simp only [responseRetainedTest, hi, ite_false] at hiTest
          obtain ⟨_, hiDyad, _, _, hiTT, _⟩ := hiTest
          have hd : di ≤ C * b^(5/3 : ℝ) := by
            rw [mul_comm]
            exact ((div_le_iff₀ hCpos).mp hiDyad).trans (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow ha₀ hab (by norm_num)) hCpos.le)
          have hCutoff : di^(3/20 : ℝ) ≤ C^(3/20 : ℝ) * b^(1/4 : ℝ) := by
            have hPow := Real.rpow_le_rpow (show 0 ≤ di by unfold di; positivity) hd
              (by norm_num : (0 : ℝ) ≤ 3/20)
            rwa [Real.mul_rpow hCpos.le (Real.rpow_nonneg hb₀ _), ← Real.rpow_mul hb₀,
              show (5/3 : ℝ) * (3/20) = 1/4 by norm_num] at hPow
          exact (hiTT (maxTT_mono (fun e he => hCutoff.trans_lt (hAbove b hbR e he).2)
            hjTT)).elim
        · exact (le_of_not_ge hab).trans (le_mul_of_one_le_left ha₀ hD₁)
      · exact ((le_of_not_ge hbR).trans hDR).trans
          (le_mul_of_one_le_right (zero_le_one.trans hD₁) ha₁)
  · simp only [responseRetainedTest, hj, ite_false] at hjTest
    obtain ⟨_, _, hjDyad, hjEnergy, _, _⟩ := hjTest
    have hEnergy : Body.energy c k ≤ K * a^(5/3 : ℝ) := by
      have h := retained_test_group_energy hC hR₀ patch i k spin hiTest
      change (freeTotal c.hbar k).1 ≤ (c.mass * K) * a^(5/3 : ℝ) at h
      rw [freeTotal_eq_mass_mul, mul_assoc] at h
      exact le_of_mul_le_mul_left h mass_pos
    have hd : dj ≤ C * Body.energy c k := by
      rw [mul_comm]
      exact (div_le_iff₀ hCpos).mp hjEnergy.1
    have hPrice : b^(5/3 : ℝ) ≤ (C^2 * K) * a^(5/3 : ℝ) := calc
      _ ≤ C * dj := hjDyad
      _ ≤ C * (C * Body.energy c k) := mul_le_mul_of_nonneg_left hd hCpos.le
      _ ≤ C * (C * (K * a^(5/3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEnergy hCpos.le) hCpos.le
      _ = _ := by ring
    have hK : 0 ≤ K := (sq_nonneg C).trans (le_max_left _ _)
    have hPow := Real.rpow_le_rpow (Real.rpow_nonneg hb₀ _) hPrice
      (by norm_num : (0 : ℝ) ≤ 3/5)
    rw [Real.mul_rpow (mul_nonneg (sq_nonneg C) hK) (Real.rpow_nonneg ha₀ _),
      ← Real.rpow_mul hb₀, ← Real.rpow_mul ha₀,
      show (5/3 : ℝ) * (3/5) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hPow
    exact hPow.trans (mul_le_mul_of_nonneg_right hDE ha₀)

end QG.Scalar.Fields
