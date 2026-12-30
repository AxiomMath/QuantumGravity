import QG.Oscillator.Recurrence

/-! Weyl quantization of products of single-mode radial polynomials. -/

noncomputable section

open MvPolynomial

namespace QG.Oscillator

open ScalarModel

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

/-- The squared radius in one canonical plane, in units of ℏ. -/
def modeRadius (hbar : ℝ) (i : Fin n) : PhasePoly n :=
  (hbar : ℂ)⁻¹ • ((X (.inl i)) ^ 2 + (X (.inr i)) ^ 2)

/-- Substitute the normalized squared radius into a real polynomial. -/
def modeSymbol (hbar : ℝ) (i : Fin n) (p : Polynomial ℝ) : PhasePoly n :=
  p.sum fun k a => (a : ℂ) • modeRadius hbar i ^ k

/-- The diagonal Weyl value of a real polynomial in a single mode. -/
def modeValue (p : Polynomial ℝ) (m : ℕ) : ℝ :=
  p.sum fun k a => a * modeEigen k m

theorem modeSymbol_eval (i : Fin n) (p : Polynomial ℝ) :
    modeSymbol hbar i p =
      (p.map Complex.ofRealHom).eval₂ MvPolynomial.C (modeRadius hbar i) := by
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum]
  simp only [modeSymbol, RingHom.comp_apply, smul_eq_C_mul]
  rfl

theorem modeSymbol_add (i : Fin n) (p q : Polynomial ℝ) :
    modeSymbol hbar i (p + q) = modeSymbol hbar i p + modeSymbol hbar i q := by
  unfold modeSymbol
  apply Polynomial.sum_add_index
  · intro k
    simp
  · intro k a b
    simp only [Complex.ofReal_add, add_smul]

theorem modeSymbol_smul (i : Fin n) (c : ℝ) (p : Polynomial ℝ) :
    modeSymbol hbar i (c • p) = c • modeSymbol hbar i p := by
  unfold modeSymbol
  rw [Polynomial.sum_smul_index, ← IsScalarTower.algebraMap_smul ℂ c, Polynomial.smul_sum]
  · simp only [Complex.ofReal_mul, smul_smul]
    rfl
  · intro k
    simp

@[simp] theorem modeSymbol_C (i : Fin n) (c : ℝ) :
    modeSymbol hbar i (Polynomial.C c) = (c : ℂ) • (1 : PhasePoly n) := by
  simp [modeSymbol]

@[simp] theorem modeSymbol_X_pow (i : Fin n) (k : ℕ) :
    modeSymbol hbar i (Polynomial.X ^ k) = modeRadius hbar i ^ k := by
  rw [Polynomial.X_pow_eq_monomial]
  simp [modeSymbol]

theorem modeValue_add (p q : Polynomial ℝ) (m : ℕ) :
    modeValue (p + q) m = modeValue p m + modeValue q m := by
  unfold modeValue
  exact Polynomial.sum_add_index p q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem modeValue_smul (c : ℝ) (p : Polynomial ℝ) (m : ℕ) :
    modeValue (c • p) m = c * modeValue p m := by
  unfold modeValue
  rw [Polynomial.sum_smul_index p c (fun k a => a * modeEigen k m) (fun _ => zero_mul _)]
  simpa only [smul_eq_mul, mul_assoc] using
    (p.smul_sum c (fun k a => a * modeEigen k m)).symm

@[simp] theorem modeValue_C (c : ℝ) (m : ℕ) :
    modeValue (Polynomial.C c) m = c := by
  simp [modeValue]

@[simp] theorem modeValue_X_pow (k m : ℕ) :
    modeValue (Polynomial.X ^ k) m = modeEigen k m := by
  rw [Polynomial.X_pow_eq_monomial]
  simp [modeValue]

private theorem weyl_modeRadius_mul (hh : 0 < hbar) (i : Fin n) (P : PhasePoly n) :
    weyl hbar (modeRadius hbar i * P) =
      (jordan (annihilate hbar i) * jordan (create hbar i) +
        jordan (create hbar i) * jordan (annihilate hbar i)) (weyl hbar P) := by
  calc
    _ = (hbar : ℂ)⁻¹ •
        ((jordan (polyOp hbar (.inl i))) ^ 2 + (jordan (polyOp hbar (.inr i))) ^ 2)
          (weyl hbar P) := by
      simp only [modeRadius, smul_mul_assoc, map_smul, add_mul, map_add, sq, mul_assoc,
        weyl_X_mul, LinearMap.add_apply, Module.End.mul_apply]
    _ = _ := by
      rw [jordan_pair_square hh, LinearMap.smul_apply,
        inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hh.ne')]

private theorem weyl_modeRadius_mul_packet (hh : 0 < hbar) (i : Fin n) (P : PhasePoly n)
    (f : Occupation n → ℝ)
    (hP : ∀ m, weyl hbar P (packet hbar m) = (f m : ℂ) • packet hbar m)
    (m : Occupation n) :
    weyl hbar (modeRadius hbar i * P) (packet hbar m) =
      (↑((1 / 2 : ℝ) * ((2 * (m i : ℝ) + 1) * f m +
        ((m i : ℝ) + 1) * f (m + step i) + (m i : ℝ) * f (m - step i))) : ℂ) •
        packet hbar m := by
  have hC : weyl hbar P (create hbar i (packet hbar m)) =
      (f (m + step i) : ℂ) • create hbar i (packet hbar m) := by
    rw [create_packet, hP]
  have hA : weyl hbar P (annihilate hbar i (packet hbar m)) =
      (f (m - step i) : ℂ) • annihilate hbar i (packet hbar m) := by
    simp only [annihilate_packet hh, map_smul, hP]
    exact smul_comm _ _ _
  have hAC : annihilate hbar i (create hbar i (packet hbar m)) =
      ((m i : ℂ) + 1) • packet hbar m := by
    rw [create_packet, annihilate_packet_succ hh]
  rw [weyl_modeRadius_mul hh]
  simp only [Module.End.mul_apply, jordan_apply, LinearMap.add_apply, LinearMap.smul_apply,
    hP, hC, hA, hAC, create_annihilate_packet hh, map_add, map_smul]
  push_cast
  module

private theorem weyl_modeRadius_pow_mul_packet (hh : 0 < hbar) (i : Fin n) (P : PhasePoly n)
    (g : Occupation n → ℝ)
    (hP : ∀ m, weyl hbar P (packet hbar m) = (g m : ℂ) • packet hbar m)
    (hplus : ∀ m, g (m + step i) = g m) (hminus : ∀ m, g (m - step i) = g m)
    (k : ℕ) (m : Occupation n) :
    weyl hbar (modeRadius hbar i ^ k * P) (packet hbar m) =
      (↑(modeEigen k (m i) * g m) : ℂ) • packet hbar m := by
  induction k generalizing m with
  | zero => simpa only [pow_zero, one_mul, modeEigen_zero] using hP m
  | succ k ih =>
    rw [pow_succ', mul_assoc, weyl_modeRadius_mul_packet hh i _ _ ih]
    simp only [hplus, hminus, Pi.add_apply, Pi.sub_apply, step_self, modeEigen, radialEigen]
    congr 1
    push_cast
    ring

private theorem weyl_modeSymbol_mul_packet (hh : 0 < hbar) (i : Fin n) (P : PhasePoly n)
    (g : Occupation n → ℝ)
    (hP : ∀ m, weyl hbar P (packet hbar m) = (g m : ℂ) • packet hbar m)
    (hplus : ∀ m, g (m + step i) = g m) (hminus : ∀ m, g (m - step i) = g m)
    (p : Polynomial ℝ) (m : Occupation n) :
    weyl hbar (modeSymbol hbar i p * P) (packet hbar m) =
      (↑(modeValue p (m i) * g m) : ℂ) • packet hbar m := by
  simp only [modeSymbol, modeValue, Polynomial.sum_def, Finset.sum_mul, smul_mul_assoc,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    weyl_modeRadius_pow_mul_packet hh i P g hP hplus hminus, smul_smul, Complex.ofReal_mul]
  rw [← Finset.sum_smul, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, mul_assoc]

private theorem weyl_modes_packet (hh : 0 < hbar) (s : Finset (Fin n))
    (p : Fin n → Polynomial ℝ) (m : Occupation n) :
    weyl hbar (∏ i ∈ s, modeSymbol hbar i (p i)) (packet hbar m) =
      (↑(∏ i ∈ s, modeValue (p i) (m i)) : ℂ) • packet hbar m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simp [weyl_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      weyl_modeSymbol_mul_packet hh i _ _ ih]
    · intro m
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp only [Pi.add_apply, step_ne hji, add_zero]
    · intro m
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp only [Pi.sub_apply, step_ne hji, tsub_zero]

theorem weyl_modes (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (s : Finset (Fin n)) (p : Fin n → Polynomial ℝ) :
    weyl hbar (∏ i ∈ s, modeSymbol hbar i (p i)) =
      weight hh U (fun m => ∏ i ∈ s, modeValue (p i) (m i)) := by
  apply (polyBasis hh U).ext
  intro m
  rw [polyBasis_apply, weight_unitPoly, unitPoly, map_smul, weyl_modes_packet hh, smul_comm]

end QG.Oscillator
