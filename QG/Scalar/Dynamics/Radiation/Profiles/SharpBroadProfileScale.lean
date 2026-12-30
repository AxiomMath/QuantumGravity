import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileJet

/-! Conjugation and scalar rescaling of the ordered Newton profiles. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields QG.Spectral

set_option autoImplicit false

private theorem broad_scalar_rescale (ε : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ((ε * κ : ℝ) : ℂ) * (κ : ℂ)⁻¹ = (ε : ℂ) := by
  have hκ₀ : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  rw [Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀ hκ₀, mul_one]

/-- The two homogeneous terms of a centered charge absorb the rescaling. -/
theorem broad_charge_rescale {H : Hilbert} {E : Spectrum H}
    (e : movingEnergyCore E ≃ₗ[ℂ] movingEnergyCore E) (ε : ℝ)
    {κ : ℝ} (hκ : 0 < κ) (A R : Module.End ℂ (movingEnergyCore E)) :
    let C := e.conjAlgEquiv ℂ
    let D (T : Module.End ℂ (movingEnergyCore E)) := ((κ : ℂ)⁻¹)^2 • C T
    let V (T : Module.End ℂ (movingEnergyCore E)) := (κ : ℂ)⁻¹ • C T
    C ((ε : ℂ) • R + (ε : ℂ)^2 • A) =
      ((ε * κ : ℝ) : ℂ) • V R + ((ε * κ : ℝ) : ℂ)^2 • D A := by
  dsimp only
  simp only [map_add, map_smul, smul_smul, ← mul_pow, broad_scalar_rescale ε hκ]

theorem broad_coefficients_rescale {H : Hilbert} {E : Spectrum H}
    (e : movingEnergyCore E ≃ₗ[ℂ] movingEnergyCore E) (χ ψ : ℝ → ℝ)
    (a b κ : ℝ)
    (A R B S : Module.End ℂ (movingEnergyCore E)) :
    let C := e.conjAlgEquiv ℂ
    let D (T : Module.End ℂ (movingEnergyCore E)) := ((κ : ℂ)⁻¹)^2 • C T
    let V (T : Module.End ℂ (movingEnergyCore E)) := (κ : ℂ)⁻¹ • C T
    V (broadProfileFirst χ ψ a b R S) =
      broadProfileFirst χ ψ a b (V R) (V S) ∧
    D (broadProfileSecond χ ψ a b A R B S) =
      broadProfileSecond χ ψ a b (D A) (V R) (D B) (V S) := by
  intro C D V
  let q := (κ : ℂ)⁻¹
  have h₀ (ρ : ℝ → ℝ) (x : ℝ) :
      C (newtonProfileConstantCoefficient E ρ x) = newtonProfileConstantCoefficient E ρ x := by
    simp only [newtonProfileConstantCoefficient, map_smul, map_one]
  have h₁ (ρ : ℝ → ℝ) (x : ℝ) (T : Module.End ℂ (movingEnergyCore E)) :
      newtonProfileLinearCoefficient ρ x (V T) =
        q • C (newtonProfileLinearCoefficient ρ x T) := by
    simp only [newtonProfileLinearCoefficient, V, q, map_smul, smul_smul, mul_comm]
  have h₂ (ρ : ℝ → ℝ) (x : ℝ) (T U : Module.End ℂ (movingEnergyCore E)) :
      newtonProfileQuadraticCoefficient ρ x (D T) (V U) =
        q^2 • C (newtonProfileQuadraticCoefficient ρ x T U) := by
    simp only [newtonProfileQuadraticCoefficient, D, V, q, map_add, map_smul, map_mul,
      smul_mul_smul_comm, smul_add, smul_smul, pow_two, mul_comm]
  change q • C _ = _ ∧ q^2 • C _ = _
  simp only [broadProfileFirst, broadProfileSecond, map_add, map_mul, h₀, h₁, h₂,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, smul_smul, ← pow_two, and_self]

/-- Rescaling preserves the ordered Newton pair and each retained jet term. -/
theorem broad_profile_rescale {H : Hilbert} {E : Spectrum H}
    (e : movingEnergyCore E ≃ₗ[ℂ] movingEnergyCore E) (χ ψ : ℝ → ℝ)
    (a b ε : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (A R B S : Module.End ℂ (movingEnergyCore E)) :
    let C := e.conjAlgEquiv ℂ
    let D (T : Module.End ℂ (movingEnergyCore E)) := ((κ : ℂ)⁻¹)^2 • C T
    let V (T : Module.End ℂ (movingEnergyCore E)) := (κ : ℂ)⁻¹ • C T
    C (newtonProfilePair χ ψ a b ε A R B S) =
      newtonProfilePair χ ψ a b (ε * κ) (D A) (V R) (D B) (V S) ∧
    C (newtonProfilePairJet χ ψ a b ε A R B S) =
      newtonProfilePairJet χ ψ a b (ε * κ) (D A) (V R) (D B) (V S) := by
  intro C D V
  have polynomial (ρ : ℝ → ℝ) (x : ℝ) (n : ℕ)
      (K : Module.End ℂ (movingEnergyCore E)) :
      C (newtonProfilePolynomial ρ x n K) = newtonProfilePolynomial ρ x n (C K) := by
    simp only [newtonProfilePolynomial, map_sum, map_smul, map_pow]
  constructor
  · simp only [newtonProfilePair, map_mul, polynomial]
    rw [broad_charge_rescale e ε hκ A R, broad_charge_rescale e ε hκ B S]
  · let q : ℂ := (κ : ℂ)⁻¹
    have hscale : ((ε * κ : ℝ) : ℂ) * q = (ε : ℂ) := broad_scalar_rescale ε hκ
    have hscale₂ : ((ε * κ : ℝ) : ℂ)^2 * q^2 = (ε : ℂ)^2 := by
      rw [← mul_pow, hscale]
    obtain ⟨h₁,h₂⟩ := broad_coefficients_rescale e χ ψ a b κ A R B S
    rw [broad_profile_jet, broad_profile_jet, ← h₁, ← h₂]
    change _ = _ + ((ε * κ : ℝ) : ℂ) • (q • C _) +
      ((ε * κ : ℝ) : ℂ)^2 • (q^2 • C _)
    simp only [map_add, map_smul, map_one, smul_smul, hscale, hscale₂]

end QG.Scalar.Dynamics.Radiation
