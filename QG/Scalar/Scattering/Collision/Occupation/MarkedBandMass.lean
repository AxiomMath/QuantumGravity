import QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree
import QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

/-! A mass-log bound made uniform on a lab-energy cut. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel

open private rpow_log_mass_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

theorem exists_markedMassLog_lab_bound (B : ℝ) (hB : 0 < B) (b : ℕ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ D ∈ Ioc (0 : ℝ) (1/B), ∀ P ∈ futureCone, P.1 ≤ D →
      (invariantMass P)^2 * (1+|Real.log (B*invariantMass P)|)^b ≤
        J * (D^2 * (1+|Real.log D|)^(2*b)) := by
  let L := Real.exp 2 * (b.factorial : ℝ) / 2^b
  let V := 1 + |Real.log B|
  refine ⟨L*V^b, by dsimp only [L,V]; positivity, ?_⟩
  intro D hD P hP hPD
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hmD : m ≤ D := (invariantMass_le_lab_energy hP).trans hPD
  have hBD : B*D ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hB).mp hD.2
  have hmB := mul_pos hB hm
  have hBD₀ := mul_pos hB hD.1
  have hmBD := mul_le_mul_of_nonneg_left hmD hB.le
  have h := rpow_log_mass_le (by norm_num : 0 < (2 : ℝ)) hmB hmBD hBD b
  rw [one_div, Real.log_inv, ← abs_of_nonpos (Real.log_nonpos hmB.le (hmBD.trans hBD)),
    Real.rpow_two, Real.rpow_two, mul_pow, mul_pow] at h
  have h₁ : m^2 * (1+|Real.log (B*m)|)^b ≤ L * D^2 * (1+|Real.log (B*D)|)^b := by
    apply (mul_le_mul_iff_right₀ (pow_pos hB 2)).mp
    dsimp only [L]
    convert h using 1 <;> ring
  have hlog : 1 + |Real.log (B*D)| ≤ V * (1+|Real.log D|) := by
    rw [Real.log_mul hB.ne' hD.1.ne']
    unfold V
    nlinarith only [abs_add_le (Real.log B) (Real.log D),
      mul_nonneg (abs_nonneg (Real.log B)) (abs_nonneg (Real.log D))]
  have hL : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ L * D^2 * (1+|Real.log (B*D)|)^b := h₁
    _ ≤ L * D^2 * (V*(1+|Real.log D|))^b := by gcongr
    _ = (L*V^b) * (D^2 * (1+|Real.log D|)^b) := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by unfold V; positivity)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
      exact pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by omega)


end QG.Scalar.Scattering
