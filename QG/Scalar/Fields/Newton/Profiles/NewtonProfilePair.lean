import QG.Scalar.Fields.Newton.Profiles.NewtonProfileProduct
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileProductError

/-! The two Newton multipliers in physical order, with enough terms
on the right to pay the fourth-power count cut through the cubic. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {H : Hilbert} {E : Spectrum H}

/-- The affine factor acts first. Each charge is centered before its
polynomial is formed. -/
def newtonProfilePair (χ ψ : ℝ → ℝ) (a b ε : ℝ)
    (A R B S : Module.End ℂ (movingEnergyCore E)) : Module.End ℂ (movingEnergyCore E) :=
  let K := (ε : ℂ) • R + (ε : ℂ)^2 • A
  let J := (ε : ℂ) • S + (ε : ℂ)^2 • B
  newtonProfilePolynomial χ a 11 K * newtonProfilePolynomial ψ b 11 J

/-- Keep the degree-two mixed insertion in its original order. -/
def newtonProfilePairJet (χ ψ : ℝ → ℝ) (a b ε : ℝ)
    (A R B S : Module.End ℂ (movingEnergyCore E)) : Module.End ℂ (movingEnergyCore E) :=
  let T₀ := newtonProfileConstantCoefficient E χ a
  let T₁ := newtonProfileLinearCoefficient χ a R
  let T₂ := newtonProfileQuadraticCoefficient χ a A R
  let U₀ := newtonProfileConstantCoefficient E ψ b
  let U₁ := newtonProfileLinearCoefficient ψ b S
  let U₂ := newtonProfileQuadraticCoefficient ψ b B S
  T₀*U₀ + (ε : ℂ) • (T₀*U₁ + T₁*U₀) + (ε : ℂ)^2 • (T₀*U₂ + T₁*U₁ + T₂*U₀)

/-- The right polynomial can be used as the incident column of the
next generator at every requested graph order. The same two charge
graphs determine all three coefficients. -/
theorem newton_profile_pair_bounds (hE : E.nonnegative) {N : ℕ}
    {M C w ε : ℝ} (hM : 0 ≤ M) (hC : 1 ≤ C) (hw : 0 ≤ w)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hPrice : ε*(C*(1+w)) ≤ 1)
    (χ ψ : ℝ → ℝ) (a b : ℝ)
    (hDer : ∀ i ≤ 12, ∀ q, ‖iteratedDeriv i χ q‖ ≤ M ∧ ‖iteratedDeriv i ψ q‖ ≤ M)
    (A R B S : Module.End ℂ (movingEnergyCore E))
    (hLeft : ∀ m ≤ N+44, movingCoreBound A m (m+2) C ∧ movingCoreBound R m (m+2) (C*w))
    (hRight : ∀ m ≤ N+44, movingCoreBound B m (m+2) C ∧ movingCoreBound S m (m+2) (C*w)) :
    let D := C*(1+w)
    let K := (ε : ℂ) • R + (ε : ℂ)^2 • A
    let J := (ε : ℂ) • S + (ε : ℂ)^2 • B
    (∀ m i, m+2*i ≤ N+44 → movingCoreBound (K^i) m (m+2*i) ((ε*D)^i)) →
    (∀ m i, m+2*i ≤ N+44 → movingCoreBound (J^i) m (m+2*i) ((ε*D)^i)) →
    ∀ m ≤ N, let P := newtonProfilePair χ ψ a b ε A R B S
      movingCoreBound P m (m+44) ((12*M)^2) ∧
      movingCoreBound (P - newtonProfilePairJet χ ψ a b ε A R B S) m (m+44)
        ((((11:ℝ)+4)*(11+7)+12)*M^2*(ε*D)^3) := by
  intro D K J hK hJ m hm P
  have hC₀ := zero_le_one.trans hC
  have hCD : C ≤ D := le_mul_of_one_le_right hC₀ (le_add_of_nonneg_right hw)
  have hD := hC.trans hCD
  have hRD : C*w ≤ D := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC₀
  have hp : ε*D ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hε.1 (zero_le_one.trans hD), hPrice⟩
  have hχ (i : ℕ) (hi : i ≤ 11) := (hDer i (by omega) a).1
  have hψ (i : ℕ) (hi : i ≤ 11) := (hDer i (by omega) b).2
  have hT (i : ℕ) (hi : i ≤ 11) := hK m i (by omega)
  have hU (i : ℕ) (hi : i ≤ 11) := hJ (m+2*11) i (by omega)
  constructor
  · have h := movingCoreBound_mul (by positivity : 0 ≤ ((11:ℕ) + 1 : ℝ)*M)
      (newton_profile_polynomial_bound hE a hM hp hχ hT)
      (newton_profile_polynomial_bound hE b hM hp hψ hU)
    rw [show m+44 = m+2*11+2*11 by omega, pow_two, show (12:ℝ) = (↑(11:ℕ) : ℝ)+1 by norm_num]
    exact h
  · have left (k : ℕ) (hk : k ≤ N+44) :=
      And.intro (movingCoreBound_mono hCD (hLeft k hk).1)
        (movingCoreBound_mono hRD (hLeft k hk).2)
    have right (k : ℕ) (hk : k ≤ N+44) :=
      And.intro (movingCoreBound_mono hCD (hRight k hk).1)
        (movingCoreBound_mono hRD (hRight k hk).2)
    have h := newton_profile_product hE (m := m) (n := 11) (by decide)
      hM hD hε hPrice χ ψ a b hχ hψ A R B S
      (left m (by omega)).1 (left m (by omega)).2
      (left (m+2) (by omega)).1 (left (m+2) (by omega)).2
      (right (m+2*11) (by omega)).1 (right (m+2*11) (by omega)).2
      (right (m+2*11+2) (by omega)).1 (right (m+2*11+2) (by omega)).2 hT hU
    dsimp only at h
    dsimp only [P, newtonProfilePair, newtonProfilePairJet]
    rw [Nat.cast_ofNat, show m+4*11 = m+44 by omega] at h
    exact h

end QG.Scalar.Fields
