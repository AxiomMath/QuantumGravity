import QG.Scalar.Fields.Newton.Profiles.NewtonProfileQuadratic

/-! The ordered quadratic approximation of two Newton occupation profiles. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {H : Hilbert} {E : Spectrum H}

/-- The degree-zero coefficient of a Newton occupation profile. -/
def newtonProfileConstantCoefficient (E : Spectrum H) (χ : ℝ → ℝ) (a : ℝ) :
    Module.End ℂ (movingEnergyCore E) := (χ a : ℂ) • 1

/-- The first derivative acts on the linear charge insertion. -/
def newtonProfileLinearCoefficient (χ : ℝ → ℝ) (a : ℝ)
    (R : Module.End ℂ (movingEnergyCore E)) : Module.End ℂ (movingEnergyCore E) :=
  ((deriv χ a : ℝ) : ℂ) • R

/-- The second-degree coefficient includes the quadratic charge insertion
and two ordered linear insertions. -/
def newtonProfileQuadraticCoefficient (χ : ℝ → ℝ) (a : ℝ)
    (A R : Module.End ℂ (movingEnergyCore E)) : Module.End ℂ (movingEnergyCore E) :=
  ((deriv χ a : ℝ) : ℂ) • A + ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) • (R*R)

private theorem profile_bound_rescale {T : Module.End ℂ (movingEnergyCore E)}
    {m k j : ℕ} {D C : ℝ} (hD : 0 < D) (hT : movingCoreBound T m k (D^j*C)) :
    movingCoreBound (((D : ℂ)^j)⁻¹ • T) m k C := by
  have h := movingCoreBound_smul (((D : ℂ)^j)⁻¹) hT
  simpa only [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hD.le, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero j hD.ne'), one_mul] using h

private theorem profile_coefficients_bound (hE : E.nonnegative) {m n : ℕ} (hn : 2 ≤ n)
    {M D : ℝ} (hM : 0 ≤ M) (hD : 1 ≤ D) (χ : ℝ → ℝ) (a : ℝ)
    (hχ : ∀ i ≤ n, ‖iteratedDeriv i χ a‖ ≤ M)
    (A R : Module.End ℂ (movingEnergyCore E))
    (hA : movingCoreBound A m (m+2) D) (hR : movingCoreBound R m (m+2) D)
    (hR₂ : movingCoreBound R (m+2) (m+2+2) D) :
    movingCoreBound (newtonProfileConstantCoefficient E χ a) m (m+2*n) (2*M) ∧
    movingCoreBound ((D : ℂ)⁻¹ • newtonProfileLinearCoefficient χ a R) m (m+2*n) (2*M) ∧
    movingCoreBound (((D : ℂ)^2)⁻¹ • newtonProfileQuadraticCoefficient χ a A R) m (m+2*n) (2*M) := by
  have hD₀ := zero_lt_one.trans_le hD
  have h0 : ‖(χ a : ℂ)‖ ≤ M := by
    simpa only [Complex.norm_real, iteratedDeriv_zero] using hχ 0 (Nat.zero_le _)
  have h1 : ‖((deriv χ a : ℝ) : ℂ)‖ ≤ M := by
    simpa only [Complex.norm_real, iteratedDeriv_one] using hχ 1 (by omega)
  have h2 : ‖((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans (hχ 2 hn)
  have hId : movingCoreBound (1 : Module.End ℂ (movingEnergyCore E)) m m 1 := by
    intro v
    simp
  refine ⟨?_, ?_, ?_⟩
  · apply movingCoreBound_mono_input hE (by omega : m ≤ m+2*n) (by positivity)
    exact movingCoreBound_mono (by linarith) (movingCoreBound_smul (χ a : ℂ) hId)
  · apply movingCoreBound_mono_input hE (by omega : m+2 ≤ m+2*n) (by positivity)
    apply movingCoreBound_mono (show M ≤ 2*M by linarith)
    have hLinear : movingCoreBound (newtonProfileLinearCoefficient χ a R) m (m+2) (D^1*M) := by
      apply movingCoreBound_mono _ (movingCoreBound_smul _ hR)
      rw [pow_one, mul_comm D M]
      exact mul_le_mul_of_nonneg_right h1 hD₀.le
    simpa only [pow_one] using profile_bound_rescale hD₀ hLinear
  · apply movingCoreBound_mono_input hE (by omega : m+2+2 ≤ m+2*n) (by positivity)
    apply profile_bound_rescale hD₀
    have hA' := movingCoreBound_mono_input hE (by omega : m+2 ≤ m+2+2) hD₀.le hA
    apply movingCoreBound_mono _ (movingCoreBound_add
      (movingCoreBound_smul ((deriv χ a : ℝ) : ℂ) hA')
      (movingCoreBound_smul ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ)
        (movingCoreBound_mul hD₀.le hR hR₂)))
    calc
      _ ≤ M*D + M*(D*D) := add_le_add
        (mul_le_mul_of_nonneg_right h1 hD₀.le)
        (mul_le_mul_of_nonneg_right h2 (mul_nonneg hD₀.le hD₀.le))
      _ ≤ M*(D*D) + M*(D*D) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hD₀.le hD) hM) le_rfl
      _ = _ := by ring

/-- The product of the two ordered profile polynomials has a quadratic
approximation with a cubic error in the common scaled charge size
`ε*D`. The two successive graph losses add to `4*n`. -/
theorem newton_profile_product (hE : E.nonnegative) {m n : ℕ} (hn : 2 ≤ n)
    {M D ε : ℝ} (hM : 0 ≤ M) (hD : 1 ≤ D) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hPrice : ε*D ≤ 1) (χ ψ : ℝ → ℝ) (a b : ℝ)
    (hχ : ∀ i ≤ n, ‖iteratedDeriv i χ a‖ ≤ M)
    (hψ : ∀ i ≤ n, ‖iteratedDeriv i ψ b‖ ≤ M)
    (A R B S : Module.End ℂ (movingEnergyCore E))
    (hA₀ : movingCoreBound A m (m+2) D) (hR₀ : movingCoreBound R m (m+2) D)
    (hA₂ : movingCoreBound A (m+2) (m+2+2) D) (hR₂ : movingCoreBound R (m+2) (m+2+2) D)
    (hB₀ : movingCoreBound B (m+2*n) (m+2*n+2) D)
    (hS₀ : movingCoreBound S (m+2*n) (m+2*n+2) D)
    (hB₂ : movingCoreBound B (m+2*n+2) (m+2*n+2+2) D)
    (hS₂ : movingCoreBound S (m+2*n+2) (m+2*n+2+2) D) :
    let K := (ε : ℂ) • R + (ε : ℂ)^2 • A
    let J := (ε : ℂ) • S + (ε : ℂ)^2 • B
    (∀ i ≤ n, movingCoreBound (K^i) m (m+2*i) ((ε*D)^i)) →
    (∀ i ≤ n, movingCoreBound (J^i) (m+2*n) (m+2*n+2*i) ((ε*D)^i)) →
    let T₀ := newtonProfileConstantCoefficient E χ a
    let T₁ := newtonProfileLinearCoefficient χ a R
    let T₂ := newtonProfileQuadraticCoefficient χ a A R
    let U₀ := newtonProfileConstantCoefficient E ψ b
    let U₁ := newtonProfileLinearCoefficient ψ b S
    let U₂ := newtonProfileQuadraticCoefficient ψ b B S
    movingCoreBound (newtonProfilePolynomial χ a n K * newtonProfilePolynomial ψ b n J -
      (T₀*U₀ + (ε : ℂ) • (T₀*U₁ + T₁*U₀) + (ε : ℂ)^2 • (T₀*U₂ + T₁*U₁ + T₂*U₀)))
      m (m+4*n) ((((n : ℝ)+4)*((n : ℝ)+7)+12) * M^2 * (ε*D)^3) := by
  intro K J hK hJ T₀ T₁ T₂ U₀ U₁ U₂
  let p := ε*D
  let T := newtonProfilePolynomial χ a n K
  let U := newtonProfilePolynomial ψ b n J
  let T₁' := (D : ℂ)⁻¹ • T₁
  let U₁' := (D : ℂ)⁻¹ • U₁
  let T₂' := ((D : ℂ)^2)⁻¹ • T₂
  let U₂' := ((D : ℂ)^2)⁻¹ • U₂
  have hD₀ := zero_lt_one.trans_le hD
  have hDℂ : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD₀.ne'
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hε.1 hD₀.le, hPrice⟩
  have hScale₁ : (p : ℂ) * (D : ℂ)⁻¹ = (ε : ℂ) := by
    rw [show (p : ℂ) = (ε : ℂ)*(D : ℂ) from Complex.ofReal_mul _ _,
      mul_assoc, mul_inv_cancel₀ hDℂ, mul_one]
  have hScale₂ : (p : ℂ)^2 * ((D : ℂ)^2)⁻¹ = (ε : ℂ)^2 := by
    rw [← inv_pow, ← mul_pow, hScale₁]
  have hScaleMix : (p : ℂ)^2 * ((D : ℂ)⁻¹ * (D : ℂ)⁻¹) = (ε : ℂ)^2 := by
    rw [← pow_two, ← mul_pow, hScale₁]
  have hCost : ((n : ℝ)+4) * M * D^3 * ε^3 = ((n : ℝ)+4) * M * p^3 := by
    dsimp only [p]
    ring
  have hNormT : movingCoreBound (T - (T₀ + (p : ℂ) • T₁' + (p : ℂ)^2 • T₂'))
      m (m+2*n) (((n : ℝ)+4)*M*p^3) := by
    rw [← hCost]
    simp only [T₁', T₂', smul_smul, hScale₁, hScale₂]
    exact newton_profile_quadratic hE hn hM hD hε hPrice χ a hχ A R hA₀ hR₀ hA₂ hR₂ hK
  have hNormU : movingCoreBound (U - (U₀ + (p : ℂ) • U₁' + (p : ℂ)^2 • U₂'))
      (m+2*n) (m+2*n+2*n) (((n : ℝ)+4)*M*p^3) := by
    rw [← hCost]
    simp only [U₁', U₂', smul_smul, hScale₁, hScale₂]
    exact newton_profile_quadratic hE hn hM hD hε hPrice ψ b hψ B S hB₀ hS₀ hB₂ hS₂ hJ
  obtain ⟨hT₀, hT₁, hT₂⟩ := profile_coefficients_bound hE hn hM hD χ a hχ A R hA₀ hR₀ hR₂
  obtain ⟨_, hU₁, hU₂⟩ := profile_coefficients_bound hE hn hM hD ψ b hψ B S hB₀ hS₀ hS₂
  have hU : movingCoreBound U (m+2*n) (m+2*n+2*n) (((n : ℝ)+1)*M) :=
    newton_profile_polynomial_bound hE b hM hp hψ hJ
  have h := movingCore_ordered_product T U T₀ T₁' T₂' U₀ U₁' U₂' hp
    (by positivity : 0 ≤ 2*M) (by positivity : 0 ≤ 2*M)
    (by positivity : 0 ≤ ((n : ℝ)+4)*M) hT₀ hT₁ hT₂ hU₁ hU₂ hU hNormT hNormU
  simp only [T₁', T₂', U₁', U₂', Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_add, smul_smul, hScale₁, hScale₂, hScaleMix] at h
  rw [← show m+2*n+2*n = m+4*n by omega]
  simp only [smul_add]
  convert h using 1
  dsimp only [p]
  ring

end QG.Scalar.Fields
