import QG.Oscillator.Injective
import QG.Oscillator.NumberScale

/-! Matrix entries of Weyl operators under the canonical symbol involutions. -/

noncomputable section

open MvPolynomial
open scoped InnerProductSpace ComplexConjugate

namespace QG.Oscillator

open ScalarModel

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

/-- A Weyl-core operator's matrix entry in the normalized occupation basis. -/
def coreEntry (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (A : CoreOp n)
    (i j : Occupation n) : ℂ :=
  ⟪core hh U (unitPoly hh U i), core hh U (A (unitPoly hh U j))⟫_ℂ

/-- Coefficient conjugation with the phase variables fixed. -/
def conjSymbol : PhasePoly n →+* PhasePoly n := MvPolynomial.map (starRingEnd ℂ)

def direction (v : Variable n) : Fin n := Sum.elim id id v

private def momentumSign : Variable n → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- Reverse all momentum variables and fix all position variables. -/
def reverseSymbol : PhasePoly n →ₐ[ℂ] PhasePoly n :=
  aeval fun v => momentumSign v • X v

/-- Multiply the position and momentum of mode `k` by the same scalar `σ k`. -/
def flipSymbol (σ : Fin n → ℂ) : PhasePoly n →ₐ[ℂ] PhasePoly n :=
  aeval fun v => σ (direction v) • X v

@[simp] theorem conjSymbol_X (v : Variable n) : conjSymbol (X v) = X v := by
  simp [conjSymbol]

@[simp] theorem reverseSymbol_q (k : Fin n) :
    reverseSymbol (X (.inl k) : PhasePoly n) = X (.inl k) := by
  simp [reverseSymbol, momentumSign]

@[simp] theorem reverseSymbol_p (k : Fin n) :
    reverseSymbol (X (.inr k) : PhasePoly n) = -X (.inr k) := by
  simp [reverseSymbol, momentumSign]

@[simp] theorem flipSymbol_q (σ : Fin n → ℂ) (k : Fin n) :
    flipSymbol σ (X (.inl k)) = σ k • X (.inl k) := by
  simp [flipSymbol, direction]

@[simp] theorem flipSymbol_p (σ : Fin n → ℂ) (k : Fin n) :
    flipSymbol σ (X (.inr k)) = σ k • X (.inr k) := by
  simp [flipSymbol, direction]

/-- The product of the mode signs raised to their occupation numbers. -/
def occSign (σ : Fin n → ℂ) (i : Occupation n) : ℂ :=
  ∏ k, σ k ^ i k

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem coreEntry_add (A B : CoreOp n) (i j : Occupation n) :
    coreEntry hh U (A + B) i j = coreEntry hh U A i j + coreEntry hh U B i j := by
  simp only [coreEntry, LinearMap.add_apply, map_add, inner_add_right]

theorem coreEntry_smul (z : ℂ) (A : CoreOp n) (i j : Occupation n) :
    coreEntry hh U (z • A) i j = z * coreEntry hh U A i j := by
  simp only [coreEntry, LinearMap.smul_apply, map_smul, inner_smul_right]

theorem coreEntry_one (i j : Occupation n) :
    coreEntry hh U 1 i j = if i = j then 1 else 0 := by
  classical
  change ⟪core hh U (unitPoly hh U i), core hh U (unitPoly hh U j)⟫_ℂ = _
  exact (orthonormal_iff_ite.mp (unitPoly_orthonormal hh U)) i j

theorem weyl_C (z : ℂ) : weyl hbar (C z : PhasePoly n) = z • 1 := by
  rw [show (C z : PhasePoly n) = z • 1 by simp [smul_eq_C_mul], map_smul, weyl_one]

/-- Occupation entries determine an operator on the full algebraic core. -/
theorem coreEntry_ext {A B : CoreOp n} (h : ∀ i j, coreEntry hh U A i j = coreEntry hh U B i j) :
    A = B := by
  apply (polyBasis hh U).ext
  intro j
  rw [polyBasis_apply]
  apply core_injective hh U
  apply (occupationBasis hh U).repr.injective
  apply lp.ext
  funext i
  simpa only [HilbertBasis.repr_apply_apply, occupationBasis_apply, coreEntry] using h i j

def lowerCoeff (hbar : ℝ) (v : Variable n) (m : Occupation n) : ℂ :=
  Sum.elim (fun _ => 1) (fun _ => -Complex.I) v * (scale hbar : ℂ) *
    (Real.sqrt (m (direction v)) : ℂ)

def upperCoeff (hbar : ℝ) (v : Variable n) (m : Occupation n) : ℂ :=
  Sum.elim (fun _ => 1) (fun _ => Complex.I) v * (scale hbar : ℂ) *
    (Real.sqrt (m (direction v) + 1) : ℂ)

theorem letter_on_unitPoly (v : Variable n) (m : Occupation n) :
    polyOp hbar v (unitPoly hh U m) =
      lowerCoeff hbar v m • unitPoly hh U (m - step (direction v)) +
        upperCoeff hbar v m • unitPoly hh U (m + step (direction v)) := by
  cases v with
  | inl k =>
    simp only [q_ladders hh, lowerCoeff, upperCoeff, direction, Sum.elim_inl, id_eq, one_mul,
      unitPoly_annihilate, unitPoly_create, smul_add, smul_smul]
  | inr k =>
    simp only [p_ladders hh, lowerCoeff, upperCoeff, direction, Sum.elim_inr, id_eq,
      unitPoly_annihilate, unitPoly_create, smul_sub, smul_smul, ← mul_assoc, neg_mul, neg_smul]
    abel

private theorem star_lower (v : Variable n) (m : Occupation n) :
    star (lowerCoeff hbar v m) = momentumSign v * lowerCoeff hbar v m := by
  cases v <;> simp [lowerCoeff, momentumSign]

private theorem star_upper (v : Variable n) (m : Occupation n) :
    star (upperCoeff hbar v m) = momentumSign v * upperCoeff hbar v m := by
  cases v <;> simp [upperCoeff, momentumSign]

private theorem momentumSign_sq (v : Variable n) : momentumSign v * momentumSign v = 1 := by
  cases v <;> simp [momentumSign]

theorem coreEntry_jordan (v : Variable n) (A : CoreOp n) (i j : Occupation n) :
    coreEntry hh U (jordan (polyOp hbar v) A) i j =
      (2 : ℂ)⁻¹ * (star (lowerCoeff hbar v i) * coreEntry hh U A (i - step (direction v)) j +
        star (upperCoeff hbar v i) * coreEntry hh U A (i + step (direction v)) j +
        (lowerCoeff hbar v j * coreEntry hh U A i (j - step (direction v)) +
          upperCoeff hbar v j * coreEntry hh U A i (j + step (direction v)))) := by
  rw [jordan_apply, coreEntry_smul, coreEntry_add]
  have hleft :
      coreEntry hh U (polyOp hbar v * A) i j =
        star (lowerCoeff hbar v i) * coreEntry hh U A (i - step (direction v)) j +
          star (upperCoeff hbar v i) * coreEntry hh U A (i + step (direction v)) j := by
    unfold coreEntry
    rw [Module.End.mul_apply, ← core_symmetric hh U, letter_on_unitPoly hh U]
    simp only [map_add, map_smul, inner_add_left, inner_smul_left, starRingEnd_apply]
  have hright :
      coreEntry hh U (A * polyOp hbar v) i j =
        lowerCoeff hbar v j * coreEntry hh U A i (j - step (direction v)) +
          upperCoeff hbar v j * coreEntry hh U A i (j + step (direction v)) := by
    unfold coreEntry
    rw [Module.End.mul_apply, letter_on_unitPoly hh U]
    simp only [map_add, map_smul, inner_add_right, inner_smul_right]
  rw [hleft, hright]

/-- Coefficient conjugation becomes conjugate transpose in the occupation basis. -/
theorem coreEntry_weyl_conjSymbol (P : PhasePoly n) (i j : Occupation n) :
    coreEntry hh U (weyl hbar (conjSymbol P)) i j =
      star (coreEntry hh U (weyl hbar P) j i) := by
  induction P using MvPolynomial.induction_on generalizing i j with
  | C z =>
    classical
    simp only [conjSymbol, MvPolynomial.map_C, starRingEnd_apply, weyl_C, coreEntry_smul,
      coreEntry_one, star_mul', eq_comm (a := i) (b := j)]
    split <;> simp
  | add P Q hp hq =>
    simp only [map_add, coreEntry_add, star_add, hp, hq]
  | mul_X P v hp =>
    rw [mul_comm P, map_mul, conjSymbol_X,
      weyl_X_mul, weyl_X_mul, coreEntry_jordan, coreEntry_jordan]
    simp only [hp, star_add, star_mul', star_star, star_inv₀, star_ofNat]
    ring

/-- Simultaneously reversing the momenta transposes the occupation matrix. -/
theorem coreEntry_weyl_reverseSymbol (P : PhasePoly n) (i j : Occupation n) :
    coreEntry hh U (weyl hbar (reverseSymbol P)) i j =
      coreEntry hh U (weyl hbar P) j i := by
  induction P using MvPolynomial.induction_on generalizing i j with
  | C z =>
    classical
    simp only [reverseSymbol, aeval_C, algebraMap_eq, weyl_C, coreEntry_smul, coreEntry_one,
      eq_comm (a := i) (b := j)]
  | add P Q hp hq =>
    simp only [map_add, coreEntry_add, hp, hq]
  | mul_X P v hp =>
    rw [mul_comm P, map_mul, show reverseSymbol (X v) = momentumSign v • X v by
      simp [reverseSymbol], smul_mul_assoc, map_smul, weyl_X_mul, weyl_X_mul,
      coreEntry_smul, coreEntry_jordan, coreEntry_jordan]
    simp only [hp, star_lower, star_upper]
    ring_nf
    simp only [pow_two, momentumSign_sq, one_mul]

/-- Combined coefficient conjugation and momentum reversal conjugates each entry. -/
theorem coreEntry_weyl_reverseSymbol_conjSymbol (P : PhasePoly n) (i j : Occupation n) :
    coreEntry hh U (weyl hbar (reverseSymbol (conjSymbol P))) i j =
      star (coreEntry hh U (weyl hbar P) i j) := by
  rw [coreEntry_weyl_reverseSymbol, coreEntry_weyl_conjSymbol]

theorem occSign_add (σ : Fin n → ℂ) (i j : Occupation n) :
    occSign σ (i + j) = occSign σ i * occSign σ j := by
  simp only [occSign, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem occSign_step (σ : Fin n → ℂ) (k : Fin n) :
    occSign σ (step k) = σ k := by
  rw [occSign, Finset.prod_eq_single k]
  · simp
  · intro j _ hj
    simp [step_ne hj]
  · simp

theorem occSign_sq {σ : Fin n → ℂ} (hσ : ∀ k, σ k ^ 2 = 1) (i : Occupation n) :
    occSign σ i * occSign σ i = 1 := by
  rw [occSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [← mul_pow, ← pow_two, hσ, one_pow]

private theorem mul_occSign_add_step {σ : Fin n → ℂ} (hσ : ∀ k, σ k ^ 2 = 1)
    (m : Occupation n) (k : Fin n) :
    σ k * occSign σ (m + step k) = occSign σ m := by
  rw [occSign_add, occSign_step, mul_left_comm, ← pow_two, hσ, mul_one]

private theorem mul_occSign_sub_step {σ : Fin n → ℂ} {m : Occupation n} {k : Fin n}
    (hm : 0 < m k) : σ k * occSign σ (m - step k) = occSign σ m := by
  rw [mul_comm, ← occSign_step σ k, ← occSign_add, tsub_add_cancel_of_le (step_le hm)]

theorem lowerCoeff_eq_zero {v : Variable n} {m : Occupation n}
    (hm : m (direction v) = 0) : lowerCoeff hbar v m = 0 := by
  simp [lowerCoeff, hm]

private theorem coreEntry_jordan_flip {σ : Fin n → ℂ} (hσ : ∀ k, σ k ^ 2 = 1)
    (v : Variable n) {A B : CoreOp n}
    (hAB : ∀ i j, coreEntry hh U A i j = occSign σ i * occSign σ j * coreEntry hh U B i j)
    (i j : Occupation n) :
    σ (direction v) * coreEntry hh U (jordan (polyOp hbar v) A) i j =
      occSign σ i * occSign σ j * coreEntry hh U (jordan (polyOp hbar v) B) i j := by
  let k := direction v
  have hlo (m : Occupation n) (z : ℂ) (hz : m k = 0 → z = 0) :
      σ k * (z * occSign σ (m - step k)) = occSign σ m * z := by
    by_cases hm : m k = 0
    · rw [hz hm, zero_mul, mul_zero, mul_zero]
    · rw [mul_left_comm, mul_occSign_sub_step (Nat.pos_of_ne_zero hm), mul_comm]
  have hup (m : Occupation n) (z : ℂ) :
      σ k * (z * occSign σ (m + step k)) = occSign σ m * z := by
    rw [mul_left_comm, mul_occSign_add_step hσ, mul_comm]
  have hrow {z a b t x : ℂ} (h : σ k * (z * a) = b * z) :
      σ k * (z * (a * t * x)) = b * t * (z * x) := by
    calc
      _ = (σ k * (z * a)) * (t * x) := by ring
      _ = _ := by rw [h]; ring
  have hcol {z a b t x : ℂ} (h : σ k * (z * a) = b * z) :
      σ k * (z * (t * a * x)) = t * b * (z * x) := by
    rw [mul_comm t a, hrow h, mul_comm b t]
  have hz (m : Occupation n) (hm : m k = 0) : lowerCoeff hbar v m = 0 :=
    lowerCoeff_eq_zero hm
  rw [coreEntry_jordan, coreEntry_jordan]
  simp only [hAB]
  rw [mul_left_comm (σ k) ((2 : ℂ)⁻¹)]
  simp only [mul_add]
  rw [hrow (hlo i _ (fun hi => by rw [hz i hi, star_zero])),
    hrow (hup i _), hcol (hlo j _ (hz j)), hcol (hup j _)]
  ring

/-- Flipping each canonical pair by a sign acts diagonally in the occupation basis. -/
theorem coreEntry_weyl_flipSymbol (σ : Fin n → ℂ) (hσ : ∀ k, σ k ^ 2 = 1)
    (P : PhasePoly n) (i j : Occupation n) :
    coreEntry hh U (weyl hbar (flipSymbol σ P)) i j =
      occSign σ i * occSign σ j * coreEntry hh U (weyl hbar P) i j := by
  induction P using MvPolynomial.induction_on generalizing i j with
  | C z =>
    classical
    simp only [flipSymbol, aeval_C, algebraMap_eq, weyl_C, coreEntry_smul, coreEntry_one]
    split
    · rename_i hij
      rw [hij, occSign_sq hσ, one_mul]
    · simp
  | add P Q hp hq =>
    simp only [map_add, coreEntry_add, hp, hq, mul_add]
  | mul_X P v hp =>
    rw [mul_comm P, map_mul, show flipSymbol σ (X v) = σ (direction v) • X v by simp [flipSymbol],
      smul_mul_assoc, map_smul, weyl_X_mul, weyl_X_mul, coreEntry_smul]
    exact coreEntry_jordan_flip hh U hσ v hp i j

theorem conjSymbol_eq_of_entries (P : PhasePoly n)
    (h : ∀ i j, star (coreEntry hh U (weyl hbar P) j i) = coreEntry hh U (weyl hbar P) i j) :
    conjSymbol P = P := by
  apply weyl_injective hh
  exact coreEntry_ext hh U fun i j => (coreEntry_weyl_conjSymbol hh U P i j).trans (h i j)

theorem reverseSymbol_eq_of_entries (P : PhasePoly n)
    (h : ∀ i j, coreEntry hh U (weyl hbar P) j i = coreEntry hh U (weyl hbar P) i j) :
    reverseSymbol P = P := by
  apply weyl_injective hh
  exact coreEntry_ext hh U fun i j => (coreEntry_weyl_reverseSymbol hh U P i j).trans (h i j)

theorem flipSymbol_eq_of_entries (σ : Fin n → ℂ) (hσ : ∀ k, σ k ^ 2 = 1) (P : PhasePoly n)
    (h : ∀ i j, occSign σ i * occSign σ j * coreEntry hh U (weyl hbar P) i j =
      coreEntry hh U (weyl hbar P) i j) :
    flipSymbol σ P = P := by
  apply weyl_injective hh
  exact coreEntry_ext hh U fun i j => (coreEntry_weyl_flipSymbol hh U σ hσ P i j).trans (h i j)

end QG.Oscillator
