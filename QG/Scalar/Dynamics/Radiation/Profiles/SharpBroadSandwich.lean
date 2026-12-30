import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSandwich

/-! Scalar normalization of the ordered cubic sandwich on the energy core. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Conjugating the full sandwich preserves the order of its two mixed products. -/
theorem broad_sandwich_scale {H : Hilbert} {E : Spectrum H}
    (e : movingEnergyCore E ≃ₗ[ℂ] movingEnergyCore E)
    (P B D W Q : Module.End ℂ (movingEnergyCore E))
    (φ α L : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    let C := e.conjAlgEquiv ℂ
    let V (T : Module.End ℂ (movingEnergyCore E)) := (κ : ℂ)⁻¹ • C T
    let A (T : Module.End ℂ (movingEnergyCore E)) := ((κ : ℂ)⁻¹)^2 • C T
    let l := L / κ
    let F (s : ℝ) := (s : ℂ) • (1 : Module.End ℂ (movingEnergyCore E))
    C (P * (F (L^2*α) + (L : ℂ) • W + Q) * P -
        (F (L^2*φ^2*α) + (L : ℂ) • newtonCubicFirst φ α B W + newtonCubicSecond φ α B D W Q)) =
      (κ : ℂ)^2 • (C P * (F (l^2*α) + (l : ℂ) • V W + A Q) * C P -
        (F (l^2*φ^2*α) + (l : ℂ) • newtonCubicFirst φ α (V B) (V W) +
          newtonCubicSecond φ α (V B) (A D) (V W) (A Q))) := by
  intro C V A l F
  have hκ₀ : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hL : (l : ℂ) = (L : ℂ) / (κ : ℂ) := Complex.ofReal_div L κ
  have hMiddle :
      (κ : ℂ)^2 • (F (l^2*α) + (l : ℂ) • V W + A Q) =
        C (F (L^2*α) + (L : ℂ) • W + Q) := by
    simp only [F, V, A, map_add, map_smul, map_one, smul_add, smul_smul,
      Complex.ofReal_mul, Complex.ofReal_pow, hL]
    match_scalars <;> field_simp [hκ₀]
  have hCoefficients :
      (κ : ℂ)^2 • (F (l^2*φ^2*α) + (l : ℂ) • newtonCubicFirst φ α (V B) (V W) +
          newtonCubicSecond φ α (V B) (A D) (V W) (A Q)) =
        C (F (L^2*φ^2*α) + (L : ℂ) • newtonCubicFirst φ α B W +
          newtonCubicSecond φ α B D W Q) := by
    simp only [F, V, A, newtonCubicFirst, newtonCubicSecond, map_add, map_smul, map_one, map_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add, smul_smul,
      Complex.ofReal_mul, Complex.ofReal_pow, hL]
    match_scalars <;> field_simp [hκ₀]
  have hSandwich (T : Module.End ℂ (movingEnergyCore E)) :
      (κ : ℂ)^2 • (C P * T * C P) = C P * ((κ : ℂ)^2 • T) * C P := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [map_sub, map_mul, map_mul, smul_sub, hSandwich, hMiddle, hCoefficients]

end QG.Scalar.Dynamics.Radiation
