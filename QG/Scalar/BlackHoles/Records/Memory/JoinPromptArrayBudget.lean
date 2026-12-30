import QG.Scalar.BlackHoles.Records.Memory.JoinPromptPhaseMean

/-! Weighted heat of a restored prompt on the admitted old-digit array. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel Witness Recognition

private theorem arrayNorm_sq {H : Hilbert} {J : Type} [Fintype J] (u : J → H.E) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

private theorem arrayNorm_mono {H : Hilbert} {J : Type} [Fintype J]
    (u w : J → H.E) (h : ∀ j, ‖u j‖ ≤ ‖w j‖) :
    ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [arrayNorm_sq, arrayNorm_sq]
  exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2

private theorem arrayNorm_le_sqrt {H : Hilbert} {J : Type} [Fintype J]
    (u : J → H.E) {b : ℝ} (hb : (∑ j, ‖u j‖ ^ 2) ≤ b) :
    ‖WithLp.toLp 2 u‖ ≤ Real.sqrt b := by
  have hb₀ : 0 ≤ b := (Finset.sum_nonneg fun j _ => sq_nonneg ‖u j‖).trans hb
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rwa [arrayNorm_sq, Real.sq_sqrt hb₀]

private theorem residual_vanishes_on_prompt {H : Hilbert} [FiniteDimensional ℂ H.E]
    (P : Submodule ℂ H.E) (S : Op H) {p : H.E} (hp : p ∈ P) :
    promptResidual P S p = 0 := by
  have h := promptSchurPrice_form P S p
  rw [promptSchurPrice_eq_zero P S hp, inner_zero_right, Complex.zero_re] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)

variable {H : Hilbert} [FiniteDimensional ℂ H.E]

/-- The prompt vanishes from the Schur form. The remaining bounds combine
in the Hilbert norm on the finite spectator array. -/
theorem promptSchur_residual_array_le {J : Type} [Fintype J] (P : Submodule ℂ H.E) (S : Op H)
    (actual center prompt lossColumn digitError : J → H.E)
    (hp : ∀ a, prompt a ∈ P)
    (hchart : ∀ a, actual a = prompt a + center a + lossColumn a + digitError a)
    {heat loss transport : ℝ}
    (hcenter : (∑ a, ‖S (center a)‖ ^ 2) ≤ heat)
    (hloss : (∑ a, ‖S (lossColumn a)‖ ^ 2) ≤ loss)
    (herror : (∑ a, ‖S (digitError a)‖ ^ 2) ≤ transport) :
    (∑ a, ‖promptResidual P S (actual a)‖ ^ 2) ≤
      (Real.sqrt heat + Real.sqrt loss + Real.sqrt transport) ^ 2 := by
  let L := promptResidual P S
  have hpoint (a : J) : L (actual a) = L (center a) + L (lossColumn a) + L (digitError a) := by
    conv_lhs => rw [hchart a]
    rw [map_add, map_add, map_add]
    have hp₀ : L (prompt a) = 0 := residual_vanishes_on_prompt P S (hp a)
    rw [hp₀, zero_add]
  have hL (y : H.E) : ‖L y‖ ≤ ‖S y‖ :=
    Submodule.norm_starProjection_apply_le _ _
  have harray (z : J → H.E) {k : ℝ}
      (hk : (∑ a, ‖S (z a)‖ ^ 2) ≤ k) :
      ‖WithLp.toLp 2 (fun a => L (z a))‖ ≤ Real.sqrt k :=
    (arrayNorm_mono _ _ (fun a => hL (z a))).trans (arrayNorm_le_sqrt _ hk)
  have hsum :
      WithLp.toLp 2 (fun a => L (actual a)) =
        WithLp.toLp 2 (fun a => L (center a)) + WithLp.toLp 2 (fun a => L (lossColumn a)) +
          WithLp.toLp 2 (fun a => L (digitError a)) := by
    apply PiLp.ext
    exact hpoint
  have hn : ‖WithLp.toLp 2 (fun a => L (actual a))‖ ≤
      Real.sqrt heat + Real.sqrt loss + Real.sqrt transport := by
    rw [hsum]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (harray center hcenter) (harray lossColumn hloss)))
      (harray digitError herror))
  rw [← arrayNorm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

end QG.Scalar.Records
