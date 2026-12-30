import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Symplectic projection onto a finite real subspace that is nearly closed under multiplication by `I`. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The imaginary pairing is nondegenerate on `B`, and its symplectic
projection approximately commutes with multiplication by `I`. -/
theorem stationSymplecticProjection {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (B : Submodule ℝ E)
    [Module.Finite ℝ B] {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2)
    (h : ∀ x ∈ B, ∃ y ∈ B, ‖Complex.I • x - y‖ ≤ d * ‖x‖) :
    (∀ x ∈ B, (∀ y ∈ B, (⟪x, y⟫_ℂ).im = 0) → x = 0) ∧
    ∃ p : E →ₗ[ℝ] E, (∀ x, p x ∈ B) ∧ (∀ x ∈ B, p x = x) ∧
      (∀ x, ∀ y ∈ B, (⟪x - p x, y⟫_ℂ).im = 0) ∧
      ∀ x, ‖p (Complex.I • x) - Complex.I • p x‖ ≤ 12 * d * ‖x‖ := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let J : E →ₗ[ℝ] E :=
    { toFun := fun x => Complex.I • x
      map_add' := smul_add Complex.I
      map_smul' := fun a x => smul_comm Complex.I a x }
  have hJ (x : E) : J x = Complex.I • x := rfl
  have hJnorm (x : E) : ‖J x‖ = ‖x‖ := by
    rw [hJ, norm_smul, Complex.norm_I, one_mul]
  have hJJ (x : E) : J (J x) = -x := by
    simp only [hJ, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hImag (x y : E) : ⟪J x, y⟫_ℝ = (⟪x, y⟫_ℂ).im := by
    change (⟪Complex.I • x, y⟫_ℂ).re = _
    rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  have hImagRight (x y : E) : ⟪x, J y⟫_ℝ = -(⟪x, y⟫_ℂ).im := by
    change (⟪x, Complex.I • y⟫_ℂ).re = _
    rw [inner_smul_right, Complex.I_mul_re]
  let Q := B.orthogonalProjectionOnto
  let A : B →ₗ[ℝ] B := Q.toLinearMap.comp (J.comp B.subtype)
  have hInnerQ (x : E) (b : B) : ⟪(Q x : E), (b : E)⟫_ℝ = ⟪x, (b : E)⟫_ℝ :=
    B.inner_orthogonalProjectionOnto_eq_of_mem_right b x
  have hLower (b : B) : ‖b‖ ≤ 2 * ‖A b‖ := by
    obtain ⟨y, hy, hNear⟩ := h b b.property
    have hMin : ‖J b - B.starProjection (J b)‖ ≤ ‖J b - y‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨y, hy⟩ : B)
    have hSum := norm_add_le (J b - B.starProjection (J b)) (B.starProjection (J b))
    rw [sub_add_cancel, hJnorm] at hSum
    change ‖b‖ ≤ ‖J b - B.starProjection (J b)‖ + ‖A b‖ at hSum
    have hHalf := mul_le_mul_of_nonneg_right hd' (norm_nonneg b)
    have hErr : ‖J b - B.starProjection (J b)‖ ≤ d * ‖b‖ := hMin.trans hNear
    linarith only [hSum, hErr, hHalf]
  have hInj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro b hb
    have hBound := hLower b
    rw [hb, norm_zero, mul_zero] at hBound
    exact norm_le_zero_iff.mp hBound
  let e := LinearEquiv.ofBijective A ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩
  let pB : E →ₗ[ℝ] B := e.symm.toLinearMap.comp (Q.toLinearMap.comp J)
  let p : E →ₗ[ℝ] E := B.subtype.comp pB
  have hMem (x : E) : p x ∈ B := (pB x).property
  have hFix (x : E) (hx : x ∈ B) : p x = x := by
    change ((e.symm (e (⟨x, hx⟩ : B)) : B) : E) = x
    rw [e.symm_apply_apply]
  have hProj (x : E) : Q (J (p x)) = Q (J x) := e.apply_symm_apply _
  have hOrth (x : E) (y : E) (hy : y ∈ B) : (⟪x - p x, y⟫_ℂ).im = 0 := by
    have hz : Q (J (x - p x)) = 0 := by
      rw [map_sub, map_sub, hProj, sub_self]
    have hInner := hInnerQ (J (x - p x)) (⟨y, hy⟩ : B)
    rw [hz] at hInner
    simpa only [Submodule.coe_zero, inner_zero_left, hImag] using hInner.symm
  have hBoundOnQ (x : E) : ‖p x‖ ≤ 2 * ‖Q (J x)‖ := by
    have hBound := hLower (pB x)
    change ‖p x‖ ≤ 2 * ‖Q (J (p x))‖ at hBound
    rwa [hProj] at hBound
  have hBound (x : E) : ‖p x‖ ≤ 2 * ‖x‖ := by
    refine (hBoundOnQ x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (B.norm_orthogonalProjectionOnto_apply_le (J x)).trans_eq (hJnorm x)
  have hProjectionResidual (r : E) (hr : ∀ y ∈ B, (⟪r, y⟫_ℂ).im = 0) :
      ‖Q r‖ ≤ d * ‖r‖ := by
    let b := Q r
    obtain ⟨z, hz, hNear⟩ := h b b.property
    have hZero : ⟪r, J z⟫_ℝ = 0 := by rw [hImagRight, hr z hz, neg_zero]
    have hRotate : J (J b - z) = -((b : E) + J z) := by
      rw [map_sub, hJJ, neg_add, sub_eq_add_neg]
    have hNear' : ‖(b : E) + J z‖ ≤ d * ‖b‖ := by
      calc
        _ = ‖J (J b - z)‖ := by rw [hRotate, norm_neg]
        _ = ‖J b - z‖ := hJnorm _
        _ ≤ _ := hNear
    have hSquare : ‖b‖ ^ 2 ≤ ‖r‖ * (d * ‖b‖) := calc
      ‖b‖ ^ 2 = ⟪r, (b : E)⟫_ℝ :=
        (real_inner_self_eq_norm_sq (b : E)).symm.trans (hInnerQ r b)
      _ = ⟪r, (b : E) + J z⟫_ℝ := by rw [inner_add_right, hZero, add_zero]
      _ ≤ _ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hNear' (norm_nonneg r))
    change ‖b‖ ≤ d * ‖r‖
    by_cases hb : ‖b‖ = 0
    · rw [hb]
      exact mul_nonneg hd (norm_nonneg r)
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb))
      nlinarith only [hSquare]
  have hMove (b : E) (hb : b ∈ B) : ‖p (J b) - J b‖ ≤ 3 * d * ‖b‖ := by
    obtain ⟨y, hy, hNear⟩ := h b hb
    change ‖J b - y‖ ≤ d * ‖b‖ at hNear
    calc
      ‖p (J b) - J b‖ = ‖p (J b - y) - (J b - y)‖ := by
        rw [map_sub, hFix y hy]
        congr 1
        abel
      _ ≤ ‖p (J b - y)‖ + ‖J b - y‖ := norm_sub_le _ _
      _ ≤ 2 * ‖J b - y‖ + ‖J b - y‖ := add_le_add (hBound _) le_rfl
      _ ≤ _ := by linarith only [hNear]
  refine ⟨?_, p, hMem, hFix, hOrth, ?_⟩
  · intro x hx hZero
    let b : B := Q (J x)
    have hInner := hInnerQ (J x) b
    change ⟪(b : E), (b : E)⟫_ℝ = ⟪J x, (b : E)⟫_ℝ at hInner
    rw [real_inner_self_eq_norm_sq, hImag, hZero b b.property] at hInner
    have hb : b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hInner)
    have hBound := hLower (⟨x, hx⟩ : B)
    change ‖x‖ ≤ 2 * ‖b‖ at hBound
    rw [hb, norm_zero, mul_zero] at hBound
    exact norm_le_zero_iff.mp hBound
  · intro x
    let b := p x
    let r := x - b
    have hx : b + r = x := by dsimp [r]; abel
    have hb : ‖b‖ ≤ 2 * ‖x‖ := hBound x
    have hr : ‖r‖ ≤ 3 * ‖x‖ := by linarith only [norm_sub_le x b, hb]
    have hCost : ‖p (J r)‖ ≤ 2 * d * ‖r‖ := by
      have hp := hBoundOnQ (J r)
      rw [hJJ, map_neg, norm_neg] at hp
      exact hp.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hProjectionResidual r (hOrth x)) (by norm_num))
    have hDiff : p (J x) - J b = (p (J b) - J b) + p (J r) := by
      rw [← hx, map_add, map_add]
      abel
    change ‖p (J x) - J b‖ ≤ _
    calc
      _ = ‖(p (J b) - J b) + p (J r)‖ := congrArg norm hDiff
      _ ≤ ‖p (J b) - J b‖ + ‖p (J r)‖ := norm_add_le _ _
      _ ≤ 3 * d * ‖b‖ + 2 * d * ‖r‖ := add_le_add (hMove b (hMem x)) hCost
      _ ≤ 3 * d * (2 * ‖x‖) + 2 * d * (3 * ‖x‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
          (mul_le_mul_of_nonneg_left hr (by positivity))
      _ = _ := by ring

end QG.Scalar.Measurements.Stations
