import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGalerkin

/-! Differentiation in operator norm of a cylindrical Fourier multiplier
with a frequency-uniform second derivative bound. -/

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem scalar_multiplier_remainder (w dw ddw : ℝ → ℂ) (L : ℝ)
    (h₁ : ∀ t, HasDerivAt w (dw t) t) (h₂ : ∀ t, HasDerivAt dw (ddw t) t)
    (hL : ∀ t, ‖ddw t‖ ≤ L) (t x : ℝ) :
    ‖w x - w t - (x - t) • dw t‖ ≤ L * ‖x - t‖ ^ 2 := by
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL t)
  have hLip (z : ℝ) : ‖dw z - dw t‖ ≤ L * ‖z - t‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (h₂ y).hasDerivWithinAt) (fun y _ => hL y) (mem_univ t) (mem_univ z)
  let F (y : ℝ) := w y - (y - t) • dw t
  have hF (y : ℝ) : HasDerivAt F (dw y - dw t) y := by
    have hh := ((hasDerivAt_id' y).sub_const t).smul_const (dw t)
    simpa only [one_smul] using (h₁ y).fun_sub hh
  have h := (convex_uIcc t x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hF y).hasDerivWithinAt) (C := L * ‖x - t‖)
    (fun y hy => (hLip y).trans (mul_le_mul_of_nonneg_left (by
      simpa only [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc hy) hL₀))
    (left_mem_uIcc (a := t) (b := x)) right_mem_uIcc
  have he : F x - F t = w x - w t - (x - t) • dw t := by
    simp only [F, sub_self, zero_smul, sub_zero]
    abel
  rw [he, mul_assoc, ← pow_two] at h
  exact h

/-- Uniform scalar second derivative bounds give the same differentiability
in the operator norm on cylindrical L². -/
theorem hasDerivAt_cylinderMultiplier_of_symbol
    (A B : ℝ → CylinderL2 →L[ℂ] CylinderL2)
    (w dw ddw : ℝ → PhaseFrequency → ℂ) (L t : ℝ)
    (hA : ∀ x v, ⇑(A x v) =ᵐ[phaseFrequencyMeasure] fun p => w x p * v p)
    (hB : ∀ x v, ⇑(B x v) =ᵐ[phaseFrequencyMeasure] fun p => dw x p * v p)
    (h₁ : ∀ p x, HasDerivAt (fun y => w y p) (dw x p) x)
    (h₂ : ∀ p x, HasDerivAt (fun y => dw y p) (ddw x p) x)
    (hL : ∀ p x, ‖ddw x p‖ ≤ L) : HasDerivAt A (B t) t := by
  apply HasDerivAt.of_isLittleO
  apply IsBigO.trans_isLittleO _ (isLittleO_pow_sub_sub t (m := 2) (by decide))
  apply isBigO_of_le' (c := L)
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ((norm_nonneg _).trans (hL 0 t)) (sq_nonneg _))
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := v)
  change ∀ᵐ p ∂phaseFrequencyMeasure,
    ‖((A x v - A t v) - (x - t) • (B t v)) p‖ ≤ _
  filter_upwards [Lp.coeFn_sub (A x v - A t v) ((x - t) • B t v), Lp.coeFn_sub (A x v) (A t v),
    Lp.coeFn_smul (x - t) (B t v), hA x v, hA t v, hB t v] with p hp hq hs hx ht hb
  rw [hp, Pi.sub_apply, hq, Pi.sub_apply, hs, Pi.smul_apply, hx, ht, hb]
  rw [← smul_mul_assoc, ← sub_mul, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (scalar_multiplier_remainder (fun y => w y p) (fun y => dw y p) (fun y => ddw y p) L
      (h₁ p) (h₂ p) (hL p) t x) (norm_nonneg _)

end QG.Scalar.Geometry.AuxiliaryPrice
