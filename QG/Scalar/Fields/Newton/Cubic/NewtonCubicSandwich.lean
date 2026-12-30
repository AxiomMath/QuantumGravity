import QG.Scalar.Fields.Transfers.MovingOrderedSandwich

/-! The first two ordered coefficients of the cubic sandwich on the
joint smooth core. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {J : Spectrum H}

local notation "CoreEnd" => Module.End ℂ (movingEnergyCore J)

/-- The coefficient at order L in the unscaled sandwich. -/
def newtonCubicFirst (φ α : ℝ) (B W : CoreEnd) : CoreEnd :=
  ((2*φ*α : ℝ) : ℂ) • B + ((φ^2 : ℝ) : ℂ) • W

/-- The constant coefficient in the unscaled sandwich, with the two
orders of the mixed product retained. -/
def newtonCubicSecond (φ α : ℝ) (B D W Q : CoreEnd) : CoreEnd :=
  ((φ^2 : ℝ) : ℂ) • Q + (φ : ℂ) • (B*W + W*B) +
    (α : ℂ) • (B*B + ((2*φ : ℝ) : ℂ) • D)

/-- Normalize the insertion by L², apply the ordered sandwich estimate,
and return the three coefficients and the inverse-scale error. -/
theorem newton_cubic_sandwich (P B D W Q T : CoreEnd) (φ α : ℝ)
    {m k l n : ℕ} {L A : ℝ} (hL : 1 ≤ L) (hA : 1 ≤ A) :
    let ε : ℝ := L⁻¹
    let F : CoreEnd := (φ : ℂ) • 1
    let G : CoreEnd := (α : ℂ) • 1
    movingCoreBound P m k A ∧ movingCoreBound P l n A →
    movingCoreBound F m k A ∧ movingCoreBound F l n A →
    movingCoreBound B m k A ∧ movingCoreBound B l n A →
    movingCoreBound D m k A ∧ movingCoreBound D l n A →
    movingCoreBound (P - (F + (ε : ℂ) • B + (ε : ℂ)^2 • D)) m k (A*ε^3) ∧
      movingCoreBound (P - (F + (ε : ℂ) • B + (ε : ℂ)^2 • D)) l n (A*ε^3) →
    movingCoreBound G k l A → movingCoreBound W k l A →
    movingCoreBound Q k l A → movingCoreBound T k l A →
    movingCoreBound
      (P * ((((L^2*α : ℝ) : ℂ) • 1 + (L : ℂ) • W) + Q + (ε : ℂ) • T) * P -
        ((((L^2*φ^2*α : ℝ) : ℂ) • 1 + (L : ℂ) • newtonCubicFirst φ α B W) +
          newtonCubicSecond φ α B D W Q)) m n (100*A^3/L) := by
  intro ε F G hP hF hB hD hPerr hG hW hQ hT
  have hL₀ := zero_lt_one.trans_le hL
  have hA₀ := zero_le_one.trans hA
  have hε : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hL₀.le, inv_le_one_of_one_le₀ hL⟩
  have hNorm : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.1]
  let V := G + (ε : ℂ) • W + (ε : ℂ)^2 • Q + (ε : ℂ)^3 • T
  have hV : movingCoreBound V k l (4*A) := by
    have h := movingCoreBound_add
      (movingCoreBound_add (movingCoreBound_add hG (movingCoreBound_smul (ε : ℂ) hW))
        (movingCoreBound_smul ((ε : ℂ)^2) hQ)) (movingCoreBound_smul ((ε : ℂ)^3) hT)
    simp only [norm_pow, hNorm] at h
    apply movingCoreBound_mono _ h
    linarith only [mul_le_mul_of_nonneg_right hε.2 hA₀,
      mul_le_mul_of_nonneg_right (pow_le_one₀ hε.1 hε.2 (n := 2)) hA₀,
      mul_le_mul_of_nonneg_right (pow_le_one₀ hε.1 hε.2 (n := 3)) hA₀]
  have hVerr : movingCoreBound (V - (G + (ε : ℂ) • W + (ε : ℂ)^2 • Q)) k l (A*ε^3) := by
    rw [show V - (G + (ε : ℂ) • W + (ε : ℂ)^2 • Q) = (ε : ℂ)^3 • T by
      unfold V
      abel]
    have h := movingCoreBound_smul ((ε : ℂ)^3) hT
    rw [norm_pow, hNorm, mul_comm] at h
    exact h
  have hSand := movingCore_ordered_sandwich P V F B D G W Q hε
    hA₀ hA₀ hA₀ hA₀ (by positivity : 0 ≤ 4*A)
    hF.1 hB.1 hD.1 hF.2 hB.2 hD.2 hP.2 hG hW hQ hV hPerr.1 hPerr.2 hVerr
  have hConst : F*G*F = ((φ^2*α : ℝ) : ℂ) • (1 : CoreEnd) := by
    simp only [F, G, mul_smul_comm, mul_one, smul_smul,
      Complex.ofReal_mul, Complex.ofReal_pow]
    module
  have hFirst : F*G*B + F*W*F + B*G*F = newtonCubicFirst φ α B W := by
    simp only [F, G, newtonCubicFirst, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    module
  have hSecond : F*G*D + F*W*B + F*Q*F + B*G*B + B*W*F + D*G*F =
      newtonCubicSecond φ α B D W Q := by
    simp only [F, G, newtonCubicSecond, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul, smul_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    module
  dsimp only at hSand
  rw [hConst, hFirst, hSecond] at hSand
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₀.ne'
  have hεℂ : (ε : ℂ) = (L : ℂ)⁻¹ := Complex.ofReal_inv L
  have hScale₁ : (L : ℂ)^2 * (ε : ℂ) = (L : ℂ) := by rw [hεℂ]; field_simp
  have hScale₂ : (L : ℂ)^2 * (ε : ℂ)^2 = 1 := by rw [hεℂ]; field_simp
  have hScale₃ : (L : ℂ)^2 * (ε : ℂ)^3 = (ε : ℂ) := by rw [hεℂ]; field_simp
  have hMiddle : (L : ℂ)^2 • V =
      (((L^2*α : ℝ) : ℂ) • 1 + (L : ℂ) • W) + Q + (ε : ℂ) • T := by
    simp only [V, G, smul_add, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow,
      hScale₁, hScale₂, hScale₃, one_smul]
  have hScale :
      (L : ℂ)^2 • (P*V*P - (((φ^2*α : ℝ) : ℂ) • 1 +
        (ε : ℂ) • newtonCubicFirst φ α B W + (ε : ℂ)^2 • newtonCubicSecond φ α B D W Q)) =
      P * ((((L^2*α : ℝ) : ℂ) • 1 + (L : ℂ) • W) + Q + (ε : ℂ) • T) * P -
        ((((L^2*φ^2*α : ℝ) : ℂ) • 1 + (L : ℂ) • newtonCubicFirst φ α B W) +
          newtonCubicSecond φ α B D W Q) := by
    rw [smul_sub]
    congr 1
    · rw [← hMiddle, mul_smul_comm, smul_mul_assoc]
    · simp only [smul_add, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow,
        hScale₁, hScale₂, one_smul, mul_assoc]
  have hBound := movingCoreBound_smul ((L : ℂ)^2) hSand
  rw [hScale, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL₀.le] at hBound
  apply movingCoreBound_mono _ hBound
  calc
    _ = 34*A^3/L := by
      dsimp only [ε]
      field_simp [hL₀.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hA₀ _)) hL₀.le

end QG.Scalar.Fields
