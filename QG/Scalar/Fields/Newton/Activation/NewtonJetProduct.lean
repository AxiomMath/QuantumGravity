import QG.Scalar.Fields.Newton.Activation.NewtonJetTruncate

/-! Ordered composition of cubic jets with a fourth-order graph error. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

variable {H : Hilbert} {J : Spectrum H}

local notation "CoreEnd" => Module.End ℂ (movingEnergyCore J)

/-- Expand the right column first and retain only the degrees of the left
column that contribute through cubic order. The error costs order 128
on the input to the ordered product. -/
theorem NewtonJetBounds.mul {V : Unitary H H} {T S : Op H} {L a b C D : ℝ}
    {U Q R X Y Z : CoreEnd}
    (ht : NewtonJetBounds V T L b U Q R C) (hs : NewtonJetBounds V S L a X Y Z D)
    (hJ : J.nonnegative) (hL : 1 ≤ L) :
    NewtonJetBounds V (T * S) L (b * a)
      ((b : ℂ) • X + (a : ℂ) • U)
      ((b : ℂ) • Y + (a : ℂ) • Q + U * X)
      ((b : ℂ) • Z + (a : ℂ) • R + U * Y + Q * X)
      (32 * C * D) := by
  have hC : 0 ≤ C := (norm_nonneg T).trans ht.op
  have hD : 0 ≤ D := (norm_nonneg S).trans hs.op
  have hCD : 0 ≤ C * D := mul_nonneg hC hD
  have hb (A : CoreEnd) (m n : ℕ) (hA : movingCoreBound A m n D) :
      movingCoreBound ((b : ℂ) • A) m n (C * D) := by
    apply movingCoreBound_mono _ (movingCoreBound_smul (b : ℂ) hA)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht.scalar hD
  have ha (A : CoreEnd) (m n : ℕ) (hA : movingCoreBound A m n C) :
      movingCoreBound ((a : ℂ) • A) m n (C * D) := by
    apply movingCoreBound_mono _ (movingCoreBound_smul (a : ℂ) hA)
    rw [Complex.norm_real, Real.norm_eq_abs, mul_comm C D]
    exact mul_le_mul_of_nonneg_right hs.scalar hC
  constructor
  · exact ((norm_mul_le T S).trans (mul_le_mul ht.op hs.op (norm_nonneg _) hC)).trans (by linarith)
  · rw [abs_mul]
    exact (mul_le_mul ht.scalar hs.scalar (abs_nonneg _) hC).trans (by linarith)
  · intro m hm
    apply movingCoreBound_mono _ (movingCoreBound_add (hb X _ _ (hs.linear m hm))
      (ha U _ _ (ht.linear m hm)))
    linarith
  · intro m hm
    have hUX : movingCoreBound (U * X) m (m + 64) (C * D) :=
      movingCoreBound_mul hC (ht.linear m (by omega)) (hs.linear (m + 32) hm)
    apply movingCoreBound_mono _ (movingCoreBound_add
      (movingCoreBound_add (hb Y _ _ (hs.quadratic m hm)) (ha Q _ _ (ht.quadratic m hm))) hUX)
    linarith
  · intro m hm
    have hUY : movingCoreBound (U * Y) m (m + 96) (C * D) :=
      movingCoreBound_mul hC (ht.linear m (by omega)) (hs.quadratic (m + 32) hm)
    have hQX : movingCoreBound (Q * X) m (m + 96) (C * D) :=
      movingCoreBound_mul hC (ht.quadratic m (by omega)) (hs.linear (m + 64) hm)
    apply movingCoreBound_mono _ (movingCoreBound_add (movingCoreBound_add
      (movingCoreBound_add (hb Z _ _ (hs.cubic m hm)) (ha R _ _ (ht.cubic m hm))) hUY) hQX)
    linarith
  · intro v
    obtain ⟨ht₁, ht₂, ht₃⟩ := ht.truncate hJ hL
    let s : ℂ := (L⁻¹ : ℝ)
    have hInv : 0 ≤ L⁻¹ := inv_nonneg.mpr (zero_le_one.trans hL)
    have hsNorm : ‖s‖ = L⁻¹ := Complex.norm_of_nonneg hInv
    let p := L⁻¹ ^ 4 * ‖movingCorePower J 128 v‖
    have hCDp : 0 ≤ C * D * p := by dsimp [p]; positivity
    let W : movingEnergyCore J →ₗ[ℂ] H.E := V.toLinearMap.comp (movingEnergyCore J).subtype
    let P := newtonJetColumn L (b * a)
      ((b : ℂ) • X + (a : ℂ) • U)
      ((b : ℂ) • Y + (a : ℂ) • Q + U * X)
      ((b : ℂ) • Z + (a : ℂ) • R + U * Y + Q * X)
    let eS := S (W v) - W (newtonJetColumn L a X Y Z v)
    let e₀ := T (W v) - W (newtonJetColumn L b U Q R v)
    let e₁ := T (W (X v)) - W (newtonJetColumn L b U Q 0 (X v))
    let e₂ := T (W (Y v)) - W (newtonJetColumn L b U 0 0 (Y v))
    let e₃ := T (W (Z v)) - W (newtonJetColumn L b 0 0 0 (Z v))
    have hRight : ‖T eS‖ ≤ C * D * p := calc
      _ ≤ C * ‖eS‖ := (T.le_opNorm eS).trans (mul_le_mul_of_nonneg_right ht.op (norm_nonneg _))
      _ ≤ C * (D * p) := mul_le_mul_of_nonneg_left (hs.error v) hC
      _ = _ := (mul_assoc C D p).symm
    have hConst : ‖(a : ℂ) • e₀‖ ≤ C * D * p := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hs.scalar (ht.error v) (norm_nonneg _) hD).trans_eq (by ring)
    have hScaled (k j : ℕ) (hkj : k + j = 4) (w : movingEnergyCore J) (e : H.E)
        (he : ‖e‖ ≤ 6 * C * (L⁻¹ ^ j * ‖movingCorePower J (32 * j) w‖))
        (hw : ‖movingCorePower J (32 * j) w‖ ≤ D * ‖movingCorePower J 128 v‖) :
        ‖s ^ k • e‖ ≤ 6 * (C * D) * p := by
      rw [norm_smul, norm_pow, hsNorm]
      calc
        _ ≤ L⁻¹ ^ k * (6 * C * (L⁻¹ ^ j * ‖movingCorePower J (32 * j) w‖)) :=
          mul_le_mul_of_nonneg_left he (pow_nonneg hInv _)
        _ ≤ L⁻¹ ^ k * (6 * C * (L⁻¹ ^ j * (D * ‖movingCorePower J 128 v‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hw (pow_nonneg hInv _)) (by positivity))
            (pow_nonneg hInv _)
        _ = 6 * (C * D) * ((L⁻¹ ^ k * L⁻¹ ^ j) * ‖movingCorePower J 128 v‖) := by ring
        _ = _ := by rw [← pow_add, hkj]
    have h₁ : ‖s • e₁‖ ≤ 6 * (C * D) * p := by
      simpa only [pow_one] using hScaled 1 3 (by decide) (X v) e₁ (ht₃ (X v))
        (hs.linear 96 (by decide) v)
    have h₂ : ‖s ^ 2 • e₂‖ ≤ 6 * (C * D) * p :=
      hScaled 2 2 (by decide) (Y v) e₂ (ht₂ (Y v)) (hs.quadratic 64 (by decide) v)
    have h₃ : ‖s ^ 3 • e₃‖ ≤ 6 * (C * D) * p :=
      hScaled 3 1 (by decide) (Z v) e₃ (by
        rw [pow_one, Nat.mul_one]
        exact ht₁ (Z v)) (hs.cubic 32 (by decide) v)
    have hEq : (T * S) (W v) - W (P v) =
        T eS + (a : ℂ) • e₀ + s • e₁ + s ^ 2 • e₂ + s ^ 3 • e₃ := by
      change T (S (W v)) - _ = _
      simp only [P, eS, e₀, e₁, e₂, e₃, s, newtonJetColumn, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply, map_add,
        map_sub, map_smul, smul_zero, add_zero, Complex.ofReal_mul, smul_add, smul_sub, smul_smul]
      module
    change ‖(T * S) (W v) - W (P v)‖ ≤ (32 * C * D) * p
    rw [hEq]
    calc
      _ ≤ ‖T eS‖ + ‖(a : ℂ) • e₀‖ + ‖s • e₁‖ + ‖s ^ 2 • e₂‖ + ‖s ^ 3 • e₃‖ := by
        linarith only [norm_add_le (T eS) ((a : ℂ) • e₀),
          norm_add_le (T eS + (a : ℂ) • e₀) (s • e₁),
          norm_add_le (T eS + (a : ℂ) • e₀ + s • e₁) (s ^ 2 • e₂),
          norm_add_le (T eS + (a : ℂ) • e₀ + s • e₁ + s ^ 2 • e₂) (s ^ 3 • e₃)]
      _ ≤ _ := by linarith only [hCDp, hRight, hConst, h₁, h₂, h₃]

end QG.Scalar.Fields
