import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePair

/-! Exact operator reductions when a Newton profile is locally constant at its centre. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H}

private theorem profile_polynomial_of_locally_const {φ : ℝ → ℝ} {a c : ℝ}
    (h : φ =ᶠ[𝓝 a] fun _ => c) (n : ℕ) (K : Module.End ℂ (movingEnergyCore E)) :
    newtonProfilePolynomial φ a n K = (c : ℂ) • 1 := by
  rw [newtonProfilePolynomial, Finset.sum_eq_single 0]
  · simp [h.eq_of_nhds]
  · intro i _ hi
    rw [h.iteratedDeriv_eq i, iteratedDeriv_const, ite_eq_right hi]
    simp
  · simp

private theorem profile_coefficients_of_locally_const {φ : ℝ → ℝ} {a c : ℝ}
    (h : φ =ᶠ[𝓝 a] fun _ => c) (A R : Module.End ℂ (movingEnergyCore E)) :
    newtonProfileConstantCoefficient E φ a = (c : ℂ) • 1 ∧
      newtonProfileLinearCoefficient φ a R = 0 ∧
      newtonProfileQuadraticCoefficient φ a A R = 0 := by
  have h₁ : deriv φ a = 0 := by
    simpa only [iteratedDeriv_one, deriv_const] using h.iteratedDeriv_eq 1
  have h₂ : iteratedDeriv 2 φ a = 0 := by
    rw [h.iteratedDeriv_eq 2, iteratedDeriv_const, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
  simp [newtonProfileConstantCoefficient, newtonProfileLinearCoefficient,
    newtonProfileQuadraticCoefficient, h.eq_of_nhds, h₁, h₂]

variable {χ ψ : ℝ → ℝ} {a b ε : ℝ} {A R B S : Module.End ℂ (movingEnergyCore E)}

/-- A locally zero affine profile annihilates the ordered polynomial. -/
theorem newton_profile_pair_zero (hψ : ψ =ᶠ[𝓝 b] fun _ => 0) :
    newtonProfilePair χ ψ a b ε A R B S = 0 := by
  rw [newtonProfilePair, profile_polynomial_of_locally_const hψ]
  simp

/-- A locally zero affine profile annihilates the ordered quadratic jet. -/
theorem newton_profile_pair_jet_zero (hψ : ψ =ᶠ[𝓝 b] fun _ => 0) :
    newtonProfilePairJet χ ψ a b ε A R B S = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := profile_coefficients_of_locally_const hψ B S
  simp [newtonProfilePairJet, h₀, h₁, h₂]

/-- A locally unit logarithmic profile leaves the affine polynomial. -/
theorem newton_profile_pair_affine (hχ : χ =ᶠ[𝓝 a] fun _ => 1) :
    newtonProfilePair χ ψ a b ε A R B S =
      newtonProfilePolynomial ψ b 11 ((ε : ℂ) • S + (ε : ℂ)^2 • B) := by
  rw [newtonProfilePair, profile_polynomial_of_locally_const hχ]
  simp

/-- A locally unit logarithmic profile leaves the affine quadratic jet. -/
theorem newton_profile_pair_jet_affine (hχ : χ =ᶠ[𝓝 a] fun _ => 1) :
    newtonProfilePairJet χ ψ a b ε A R B S =
      newtonProfileConstantCoefficient E ψ b +
        (ε : ℂ) • newtonProfileLinearCoefficient ψ b S +
        (ε : ℂ)^2 • newtonProfileQuadraticCoefficient ψ b B S := by
  obtain ⟨h₀, h₁, h₂⟩ := profile_coefficients_of_locally_const hχ A R
  simp [newtonProfilePairJet, h₀, h₁, h₂]

/-- Two locally unit profiles give the identity polynomial. -/
theorem newton_profile_pair_one (hχ : χ =ᶠ[𝓝 a] fun _ => 1)
    (hψ : ψ =ᶠ[𝓝 b] fun _ => 1) :
    newtonProfilePair χ ψ a b ε A R B S = 1 := by
  rw [newton_profile_pair_affine hχ, profile_polynomial_of_locally_const hψ]
  simp

/-- Two locally unit profiles give the identity quadratic jet. -/
theorem newton_profile_pair_jet_one (hχ : χ =ᶠ[𝓝 a] fun _ => 1)
    (hψ : ψ =ᶠ[𝓝 b] fun _ => 1) :
    newtonProfilePairJet χ ψ a b ε A R B S = 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := profile_coefficients_of_locally_const hψ B S
  rw [newton_profile_pair_jet_affine hχ, h₀, h₁, h₂]
  simp

end QG.Scalar.Fields
