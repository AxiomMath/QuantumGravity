import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePolynomial

/-! The ordered quadratic truncation of one Newton occupation profile. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The two insertions of the linear charge contribute at order two.
The remaining terms cost three inverse scale powers at input order
`m + 2*n`. -/
theorem newton_profile_quadratic {H : Hilbert} {E : Spectrum H}
    (hE : E.nonnegative) {m n : ℕ} (hn : 2 ≤ n)
    {M D ε : ℝ} (hM : 0 ≤ M) (hD : 1 ≤ D) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hPrice : ε * D ≤ 1) (χ : ℝ → ℝ) (a : ℝ)
    (hχ : ∀ i ≤ n, ‖iteratedDeriv i χ a‖ ≤ M)
    (A R : Module.End ℂ (movingEnergyCore E))
    (hA₀ : movingCoreBound A m (m+2) D) (hR₀ : movingCoreBound R m (m+2) D)
    (hA₂ : movingCoreBound A (m+2) (m+2+2) D) (hR₂ : movingCoreBound R (m+2) (m+2+2) D) :
    let K := (ε : ℂ) • R + (ε : ℂ)^2 • A
    (∀ i ≤ n, movingCoreBound (K^i) m (m+2*i) ((ε*D)^i)) →
    movingCoreBound (newtonProfilePolynomial χ a n K -
      ((χ a : ℂ) • 1 + (ε : ℂ) • (((deriv χ a : ℝ) : ℂ) • R) +
        (ε : ℂ)^2 • (((deriv χ a : ℝ) : ℂ) • A + ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) • (R*R))))
      m (m+2*n) (((n : ℝ)+4) * M * D^3 * ε^3) := by
  intro K hK
  let e : ℂ := ε
  let coeff (i : ℕ) : ℂ := (iteratedDeriv i χ a / i.factorial : ℝ)
  let U := e^3 • (R*A + A*R) + e^4 • (A*A)
  let tail := ∑ i ∈ Finset.Ico 3 (n+1), coeff i • K^i
  let low := (χ a : ℂ) • 1 + ((deriv χ a : ℝ) : ℂ) • K + coeff 2 • K^2
  let quadratic := (χ a : ℂ) • (1 : Module.End ℂ (movingEnergyCore E)) +
    e • (((deriv χ a : ℝ) : ℂ) • R) + e^2 • (((deriv χ a : ℝ) : ℂ) • A + coeff 2 • (R*R))
  have hCoeff {i : ℕ} (hi : i ≤ n) : ‖coeff i‖ ≤ M := by
    dsimp only [coeff]
    rw [Complex.norm_real, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (i.factorial : ℝ))]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos i)).trans (hχ i hi)
  have hSplit : newtonProfilePolynomial χ a n K = low + tail := by
    unfold newtonProfilePolynomial
    change (∑ i ∈ Finset.range (n+1), coeff i • K^i) = _
    rw [← Finset.sum_range_add_sum_Ico (fun i => coeff i • K^i) (by omega : 3 ≤ n+1)]
    congr 1
    change (∑ i ∈ Finset.range 3, coeff i • K^i) = low
    rw [show (3 : ℕ) = 2+1 by rfl, Finset.sum_range_succ,
      show (2 : ℕ) = 1+1 by rfl, Finset.sum_range_succ,
      show (1 : ℕ) = 0+1 by rfl, Finset.sum_range_succ]
    simp [low, coeff, iteratedDeriv_one]
  have hSquare : K^2 = e^2 • (R*R) + U := by
    change (e • R + e^2 • A)^2 = _
    rw [pow_two]
    simp only [U, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    module
  have hLow : low - quadratic = coeff 2 • U := by
    dsimp only [low, quadratic]
    rw [hSquare]
    change ((χ a : ℂ) • 1 + ((deriv χ a : ℝ) : ℂ) • (e • R + e^2 • A) +
      coeff 2 • (e^2 • (R*R) + U)) - _ = _
    simp only [smul_add, smul_smul]
    rw [mul_comm ((deriv χ a : ℝ) : ℂ) e, mul_comm ((deriv χ a : ℝ) : ℂ) (e^2),
      mul_comm (coeff 2) (e^2)]
    abel
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hε₀ := hε.1
  have hεD : 0 ≤ ε*D := mul_nonneg hε.1 hD₀
  have he : ‖e‖ = ε := by rw [show e = (ε : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg hε.1]
  have hU := movingCoreBound_add
    (movingCoreBound_smul (e^3) (movingCoreBound_add
      (movingCoreBound_mul hD₀ hR₀ hA₂) (movingCoreBound_mul hD₀ hA₀ hR₂)))
    (movingCoreBound_smul (e^4) (movingCoreBound_mul hD₀ hA₀ hA₂))
  simp only [norm_pow, he] at hU
  have hU' : movingCoreBound U m (m+2+2) (3 * D^2 * ε^3) := by
    apply movingCoreBound_mono _ hU
    have hε₄ : ε^4 ≤ ε^3 := pow_le_pow_of_le_one hε.1 hε.2 (by decide : 3 ≤ 4)
    calc
      _ ≤ ε^3 * (D*D + D*D) + ε^3 * (D*D) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hε₄ (mul_nonneg hD₀ hD₀))
      _ = _ := by ring
  have hLowBound : movingCoreBound (coeff 2 • U) m (m+2*n) (3 * M * D^3 * ε^3) := by
    apply movingCoreBound_mono_input hE (by omega : m+2+2 ≤ m+2*n) (by positivity)
    apply movingCoreBound_mono _ (movingCoreBound_smul _ hU')
    calc
      ‖coeff 2‖ * (3 * D^2 * ε^3) ≤ M * (3 * D^2 * ε^3) :=
        mul_le_mul_of_nonneg_right (hCoeff hn) (by positivity)
      _ ≤ M * (3 * D^3 * ε^3) := by
        have hPow : D^2 ≤ D^3 := pow_le_pow_right₀ hD (by decide : 2 ≤ 3)
        gcongr
      _ = _ := by ring
  have hTailTerm (i : ℕ) (hi : i ∈ Finset.Ico 3 (n+1)) :
      movingCoreBound (coeff i • K^i) m (m+2*n) (M * (ε*D)^3) := by
    obtain ⟨hMin, hMax⟩ := Finset.mem_Ico.mp hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp hMax
    apply movingCoreBound_mono_input hE (by omega : m+2*i ≤ m+2*n) (by positivity)
    apply movingCoreBound_mono _ (movingCoreBound_smul _ (hK i hin))
    exact mul_le_mul (hCoeff hin) (pow_le_pow_of_le_one hεD hPrice hMin) (by positivity) hM
  have hTail : movingCoreBound tail m (m+2*n) (((n:ℝ)+1) * (M * (ε*D)^3)) := by
    apply movingCoreBound_mono _ (movingCoreBound_sum (Finset.Ico 3 (n+1))
      (fun i => coeff i • K^i) (fun _ => M * (ε*D)^3) hTailTerm)
    have hCard : ((Finset.Ico 3 (n+1)).card : ℝ) ≤ (n:ℝ)+1 := by
      exact_mod_cast (Finset.card_le_card
        (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2 :
          Finset.Ico 3 (n+1) ⊆ Finset.range (n+1))).trans_eq (Finset.card_range _)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hCard (by positivity)
  change movingCoreBound (newtonProfilePolynomial χ a n K - quadratic) _ _ _
  rw [hSplit, add_sub_right_comm, hLow]
  convert movingCoreBound_add hLowBound hTail using 1
  ring

end QG.Scalar.Fields
