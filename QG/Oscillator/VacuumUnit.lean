import QG.Oscillator.Sandwich
import QG.Oscillator.EntryBounds

/-! Occupation entries of the normalized sandwiches of a radial vacuum filter. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Oscillator

open ScalarModel

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

private theorem sandwich_joint_inner (p : Polynomial ℝ) (μ ν i j : Occupation n) :
    weylEntry hh U (sandwich hbar μ ν (jointSymbol n hbar p)) i j =
      ⟪core hh U (lowerMulti hbar μ (unitPoly hh U i)),
        core hh U (weight hh U (jointValue p) (lowerMulti hbar ν (unitPoly hh U j)))⟫_ℂ := by
  unfold weylEntry
  rw [weyl_sandwich hh, weyl_joint hh U, coreEntry, Module.End.mul_apply, Module.End.mul_apply]
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ)
    (core_raiseMulti_inner hh U μ
      (weight hh U (jointValue p) (lowerMulti hbar ν (unitPoly hh U j))) (unitPoly hh U i))

/-- A radial sandwich has real entries and vanishes between states with unequal lowered occupations. -/
theorem weylEntry_sandwich_joint (p : Polynomial ℝ) (μ ν i j : Occupation n) :
    weylEntry hh U (sandwich hbar μ ν (jointSymbol n hbar p)) i j =
      if μ ≤ i ∧ ν ≤ j ∧ i - μ = j - ν then
        ((lowerFactor i μ * lowerFactor j ν * jointValue p (j - ν) : ℝ) : ℂ)
      else 0 := by
  rw [sandwich_joint_inner hh U]
  by_cases hi : μ ≤ i
  · by_cases hj : ν ≤ j
    · rw [lowerMulti_unitPoly hh U hi, lowerMulti_unitPoly hh U hj]
      simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hi, hj, true_and]
      change (lowerFactor j ν : ℂ) * ((lowerFactor i μ : ℂ) *
        coreEntry hh U (weight hh U (jointValue p)) (i - μ) (j - ν)) = _
      rw [coreEntry_weight hh U, mul_left_comm]
      by_cases he : i - μ = j - ν
      · simp [diagEntry, he, Complex.ofReal_mul, mul_assoc]
      · simp [diagEntry, he]
    · rw [lowerMulti_unitPoly_of_not_le hh U hj]
      simp [hj]
  · rw [lowerMulti_unitPoly_of_not_le hh U hi]
    simp [hi]

/-- Exchanging the raising and lowering occupations transposes the matrix. -/
theorem weylEntry_sandwich_joint_transpose (p : Polynomial ℝ) (μ ν i j : Occupation n) :
    weylEntry hh U (sandwich hbar μ ν (jointSymbol n hbar p)) i j =
      weylEntry hh U (sandwich hbar ν μ (jointSymbol n hbar p)) j i := by
  rw [weylEntry_sandwich_joint hh U, weylEntry_sandwich_joint hh U]
  by_cases h : μ ≤ i ∧ ν ≤ j ∧ i - μ = j - ν
  · obtain ⟨hi, hj, he⟩ := h
    simp only [hi, hj, he, true_and, ite_true]
    rw [mul_comm (lowerFactor i μ) (lowerFactor j ν)]
  · have h' : ¬ (ν ≤ j ∧ μ ≤ i ∧ j - ν = i - μ) :=
      fun ⟨hj, hi, he⟩ => h ⟨hi, hj, he.symm⟩
    simp [h, h']

/-- The entries of a radial sandwich are fixed by complex conjugation. -/
theorem weylEntry_sandwich_joint_star (p : Polynomial ℝ) (μ ν i j : Occupation n) :
    star (weylEntry hh U (sandwich hbar μ ν (jointSymbol n hbar p)) i j) =
      weylEntry hh U (sandwich hbar μ ν (jointSymbol n hbar p)) i j := by
  rw [weylEntry_sandwich_joint hh U]
  split <;> simp

/-- A nonzero radial sandwich entry has the sign of its raising and lowering occupations. -/
theorem weylEntry_sandwich_joint_occSign (σ : Fin n → ℂ) (hσ : ∀ k, σ k ^ 2 = 1)
    (p : Polynomial ℝ) (μ ν i j : Occupation n) :
    occSign σ i * occSign σ j * weylEntry hh U (sandwich hbar μ ν (jointSymbol n hbar p)) i j =
      occSign σ μ * occSign σ ν * weylEntry hh U (sandwich hbar μ ν (jointSymbol n hbar p)) i j := by
  by_cases h : μ ≤ i ∧ ν ≤ j ∧ i - μ = j - ν
  · obtain ⟨hi, hj, he⟩ := h
    have hsign (m k : Occupation n) (hk : k ≤ m) :
        occSign σ m = occSign σ (m - k) * occSign σ k := by
      rw [← occSign_add, tsub_add_cancel_of_le hk]
    rw [hsign i μ hi, hsign j ν hj, he]
    have hp : (occSign σ (j - ν) * occSign σ μ) * (occSign σ (j - ν) * occSign σ ν) =
        occSign σ μ * occSign σ ν := by
      rw [show (occSign σ (j - ν) * occSign σ μ) * (occSign σ (j - ν) * occSign σ ν) =
        (occSign σ (j - ν) * occSign σ (j - ν)) * (occSign σ μ * occSign σ ν) by ring,
        occSign_sq hσ, one_mul]
    rw [hp]
  · simp [weylEntry_sandwich_joint hh U, h]

private theorem vacuum_error_entry (p : Polynomial ℝ) (μ ν i j : Occupation n) :
    weylEntry hh U (sandwich hbar μ ν (jointSymbol n hbar p)) i j -
        (if i = μ ∧ j = ν then 1 else 0) =
      if μ ≤ i ∧ ν ≤ j ∧ i - μ = j - ν then
        ((lowerFactor i μ * lowerFactor j ν *
          (jointValue p (j - ν) - (if j - ν = 0 then 1 else 0)) : ℝ) : ℂ)
      else 0 := by
  rw [weylEntry_sandwich_joint hh U]
  by_cases h : μ ≤ i ∧ ν ≤ j ∧ i - μ = j - ν
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hz : j - ν = 0
    · have hj : j = ν := le_antisymm (tsub_eq_zero_iff_le.mp hz) h.2.1
      have hi : i = μ := le_antisymm (tsub_eq_zero_iff_le.mp (h.2.2.trans hz)) h.1
      subst i
      subst j
      simp
    · have hn : ¬ (i = μ ∧ j = ν) := fun h' => hz (by rw [h'.2, tsub_self])
      simp [hz, hn]
  · have hn : ¬ (i = μ ∧ j = ν) := by
      rintro ⟨rfl, rfl⟩
      exact h (by simp)
    simp [h, hn]

/-- The vacuum-filter error is supported in the stated shift band above the retained columns,
with a polynomial weight independent of the degree of the radial filter. -/
theorem weylEntry_sandwich_vacuum_bound {p : Polynomial ℝ} {a R ε : ℝ} {l r : ℕ}
    (hp : FilterFit hbar (fun m : Occupation n => if m = 0 then 1 else 0) a R ε l r p)
    (ha : 0 ≤ a) (he : 0 ≤ ε) {μ ν : Occupation n} (hμ : level μ ≤ r) (hν : level ν ≤ r)
    (i j : Occupation n) :
    EntryBound (2 * r) (r + 1) a ε i j
      (weylEntry hh U (sandwich hbar μ ν (jointSymbol n hbar p)) i j -
        (if i = μ ∧ j = ν then 1 else 0)) := by
  rw [vacuum_error_entry hh U]
  apply EntryBound.of_ne he
  intro hn
  have h : μ ≤ i ∧ ν ≤ j ∧ i - μ = j - ν := by
    by_contra hn'
    exact hn (ite_eq_right hn')
  rw [ite_eq_left h] at hn ⊢
  obtain ⟨hi, hj, hij⟩ := h
  have hm : level (j - ν) ≤ level j := level_mono tsub_le_self
  have hshift : Shift (2 * r) i j := by
    refine ⟨μ, ν, by omega, by omega, ?_⟩
    calc
      i + ν = ((i - μ) + μ) + ν := by rw [tsub_add_cancel_of_le hi]
      _ = ((j - ν) + ν) + μ := by rw [hij, add_right_comm]
      _ = j + μ := by rw [tsub_add_cancel_of_le hj]
  have hband : r + 1 ≤ level j := by
    by_contra! hsmall
    have hexact := hp.exact_on (j - ν) (hm.trans (by omega : level j ≤ r))
    simp only [hexact, sub_self, mul_zero, Complex.ofReal_zero, ne_eq, not_true_eq_false] at hn
  refine ⟨hshift, hband, ?_⟩
  have hleft : lowerFactor i μ ≤ shiftLevel j ^ r := by
    rw [lowerFactor_eq_raiseFactor hi, hij]
    exact ((raiseFactor_le_input (j - ν) μ).trans (pow_le_pow_left₀
      (shiftLevel_pos (j - ν)).le (shiftLevel_mono hm) (level μ))).trans
      (pow_le_pow_right₀ (shiftLevel_one j) hμ)
  have hright : lowerFactor j ν ≤ shiftLevel j ^ r :=
    (lowerFactor_le_input hj).trans (pow_le_pow_right₀ (shiftLevel_one j) hν)
  have hprod : lowerFactor i μ * lowerFactor j ν ≤ shiftLevel j ^ (2 * r) := by
    rw [two_mul, pow_add]
    exact mul_le_mul hleft hright (lowerFactor_pos hj).le (pow_nonneg (shiftLevel_pos j).le _)
  have hgrowth : growth a (j - ν) ≤ growth a j := by
    unfold growth
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (shiftLevel_mono hm)) ha)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (lowerFactor_pos hi), abs_of_pos (lowerFactor_pos hj)]
  have hpow : 0 ≤ shiftLevel j ^ (2 * r) := pow_nonneg (shiftLevel_pos j).le _
  calc
    _ ≤ shiftLevel j ^ (2 * r) * (ε * growth a (j - ν)) :=
      mul_le_mul hprod (hp.error (j - ν)) (abs_nonneg _) hpow
    _ ≤ shiftLevel j ^ (2 * r) * (ε * growth a j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrowth he) hpow
    _ = _ := by ring

end QG.Oscillator
