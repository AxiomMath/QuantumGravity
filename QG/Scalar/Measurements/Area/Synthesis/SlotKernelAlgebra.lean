import QG.Scalar.Measurements.Area.LowBlock.PairSquare

/-! Hilbert–Schmidt estimates for the signed corrections in the
geometric slot residual. -/

noncomputable section

open QG.Scalar.Measurements.Area.LowBlock

namespace QG.Scalar.Measurements.Area.Synthesis

section Hilbert

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slotBilinearScale (a : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ := a • B

def slotBilinearSub (B C : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ := B - C

def slotBilinearAdd (B C : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ := B + C

@[simp] theorem slotBilinearScale_apply (a : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) :
    slotBilinearScale a B x y = a * B x y := by
  simp only [slotBilinearScale, smul_apply, smul_eq_mul]

@[simp] theorem slotBilinearSub_apply (B C : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) :
    slotBilinearSub B C x y = B x y - C x y := by
  simp only [slotBilinearSub, sub_apply]

@[simp] theorem slotBilinearAdd_apply (B C : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) :
    slotBilinearAdd B C x y = B x y + C x y := by
  simp only [slotBilinearAdd, add_apply]

variable [CompleteSpace E]

private theorem slot_square_comp_difference {b : HilbertBasis ℕ ℝ E}
    {K : E →L[ℝ] E →L[ℝ] ℝ} {C δ : ℝ} (hK : SquareBound b K C)
    {S A : E →L[ℝ] E} (hS : ‖S‖ ≤ 1) (hA : ‖A‖ ≤ 1) (hDiff : ‖S-A‖ ≤ δ) :
    SquareBound b ((K.bilinearComp S S) - K.bilinearComp A A) (2*C*δ) := by
  have hLeft := hK.comp (P := S-A) (Q := S) hDiff hS
  have hRight := hK.comp (P := A) (Q := S-A) hA hDiff
  have h := hLeft.add hRight
  rw [show δ*(1*C) + 1*(δ*C) = 2*C*δ by ring] at h
  apply h.congr
  intro x y
  simp only [add_apply, sub_apply, ContinuousLinearMap.bilinearComp_apply, map_sub]
  ring

/-- Cancel the mixed retained-space part exactly and bound the remaining
Wick kernel by the two operator perturbations and the crossed bound. -/
theorem slot_square_residual_core {b : HilbertBasis ℕ ℝ E}
    {K : E →L[ℝ] E →L[ℝ] ℝ} {C δ ε : ℝ} (hK : SquareBound b K C)
    (hSymm : ∀ x y, K x y = K y x)
    (D P A e S : E →L[ℝ] E)
    (hD : ∀ x, D x = A x + P x) (heA : ∀ x, e (A x) = e x)
    (hSupp : ∀ x y, K (D x) (D y) = K x y)
    (hPP : ∀ x y, K (P x) (P y) = 0)
    (hCross : SquareBound b (K.bilinearComp P (A-e)) ε)
    (hS : ‖S‖ ≤ 1) (hA : ‖A‖ ≤ 1) (hP : ‖P‖ ≤ 1) (he : ‖e‖ ≤ 1)
    (hDiff : ‖S-A‖ ≤ δ) :
    SquareBound b ((K.bilinearComp S S - K) +
      (K.bilinearComp P (e.comp S) + (K.bilinearComp P (e.comp S)).flip)) (4*C*δ+2*ε) := by
  have h1 := slot_square_comp_difference hK hS hA hDiff
  have hComp : ‖e.comp (S-A)‖ ≤ δ := by
    calc
      _ ≤ ‖e‖*‖S-A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1*δ := mul_le_mul he hDiff (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 := hK.comp (P := P) (Q := e.comp (S-A)) hP hComp
  have h := (h1.add (h2.add h2.flip)).sub (hCross.add hCross.flip)
  rw [show 2*C*δ+(1*(δ*C)+1*(δ*C))+(ε+ε) = 4*C*δ+2*ε by ring] at h
  apply h.congr
  intro x y
  have hExpand := hSupp x y
  simp only [hD, map_add, add_apply, hPP, add_zero] at hExpand
  simp only [add_apply, sub_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, map_sub, heA]
  rw [hSymm (A x) (P y)] at hExpand
  linarith only [hExpand]

omit [CompleteSpace E] in
theorem slot_bilinear_perturbation (B : E →ₗ[ℝ] E →ₗ[ℝ] E)
    {C δ : ℝ} (hC : 0 ≤ C) (hB : ∀ x y, ‖B x y‖ ≤ C*(‖x‖*‖y‖))
    (A U V : E →L[ℝ] E) (hV : ‖V‖ ≤ 1)
    (hUdiff : ‖U-A‖ ≤ δ) (hVdiff : ‖V-A‖ ≤ δ)
    (u v : E) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hAu : A u = u) (hAv : A v = v) :
    ‖(B (V u) (V v) - U (B u v)) - (B u v - A (B u v))‖ ≤ 3*C*δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hUdiff
  have hVu : ‖V u - u‖ ≤ δ := by
    have hEq : V u - u = (V-A) u := by rw [sub_apply, hAu]
    rw [hEq]
    exact ((V-A).le_opNorm u).trans ((mul_le_mul hVdiff hu (norm_nonneg _) hδ).trans_eq (mul_one _))
  have hVv' : ‖V v - v‖ ≤ δ := by
    have hEq : V v - v = (V-A) v := by rw [sub_apply, hAv]
    rw [hEq]
    exact ((V-A).le_opNorm v).trans ((mul_le_mul hVdiff hv (norm_nonneg _) hδ).trans_eq (mul_one _))
  have hVv : ‖V v‖ ≤ 1 := (V.le_opNorm v).trans
    ((mul_le_mul hV hv (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hBv : ‖B u v‖ ≤ C := (hB u v).trans (by
    simpa only [one_mul, mul_one] using
      mul_le_mul_of_nonneg_left (mul_le_mul hu hv (norm_nonneg _) zero_le_one) hC)
  have h1 : ‖B (V u - u) (V v)‖ ≤ C*δ := (hB _ _).trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (mul_le_mul hVu hVv (norm_nonneg _) hδ) hC)
  have h2 : ‖B u (V v - v)‖ ≤ C*δ := (hB _ _).trans (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_left (mul_le_mul hu hVv' (norm_nonneg _) zero_le_one) hC)
  have h3 : ‖(U-A) (B u v)‖ ≤ C*δ := ((U-A).le_opNorm _).trans
    ((mul_le_mul hUdiff hBv (norm_nonneg _) hδ).trans_eq (mul_comm _ _))
  rw [show (B (V u) (V v) - U (B u v)) - (B u v - A (B u v)) =
    (B (V u - u) (V v) + B u (V v - v)) - (U-A) (B u v) by
      simp only [map_sub, LinearMap.sub_apply, sub_apply]
      abel]
  exact (norm_sub_le _ _).trans (by linarith only [(norm_add_le (B (V u - u) (V v))
    (B u (V v-v))), h1, h2, h3])

end Hilbert

end QG.Scalar.Measurements.Area.Synthesis
