import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeMode
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact normalized cosine pairings in physical Lebesgue measure. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel

open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine

private theorem wickVertexCubeCosine_integral_int (z : ℤ) (hz : z ≠ 0) :
    (∫ x in (0 : ℝ)..1, Real.cos ((z : ℝ) * Real.pi * x)) = 0 := by
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  rw [intervalIntegral.integral_comp_mul_left Real.cos (mul_ne_zero hz' Real.pi_ne_zero),
    mul_zero, mul_one, integral_cos, Real.sin_int_mul_pi, Real.sin_zero, sub_self, smul_zero]

private theorem wickVertexCubeCosine_integral_offDiagonal (n m : ℕ) (hnm : n ≠ m) :
    (∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) *
      Real.cos ((m : ℝ) * Real.pi * x)) = 0 := by
  let f (z : ℤ) (x : ℝ) := Real.cos ((z : ℝ) * Real.pi * x)
  have hf (z : ℤ) : IntervalIntegrable (f z) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hsum : (n : ℤ) + m ≠ 0 := by omega
  have hdiff : (n : ℤ) - m ≠ 0 := by omega
  calc
    _ = ∫ x in (0 : ℝ)..1, (f ((n : ℤ) + m) x + f ((n : ℤ) - m) x) / 2 := by
      congr 1
      funext x
      simp only [f, Int.cast_add, Int.cast_sub, Int.cast_natCast, add_mul, sub_mul,
        Real.cos_add, Real.cos_sub]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hf _) (hf _),
        wickVertexCubeCosine_integral_int _ hsum, wickVertexCubeCosine_integral_int _ hdiff]
      norm_num

private def wickVertexCubePhysicalCosine (n : ℕ) (o w x : ℝ) : ℝ :=
  relativeEntry_wickShellCosineNormal n / Real.sqrt w * Real.cos ((n : ℝ) * Real.pi * ((x - o) / w))

private theorem wickVertexCubePhysicalCosine_pair (n m : ℕ) (o w : ℝ) (hw : 0 < w) :
    (∫ x in o..o+w, wickVertexCubePhysicalCosine n o w x *
      wickVertexCubePhysicalCosine m o w x) = if n = m then 1 else 0 := by
  by_cases hnm : n = m
  · subst m
    rw [ite_eq_left (show n = n from rfl)]
    simpa only [wickVertexCubePhysicalCosine, pow_two] using
      relativeEntry_wickShell_physicalCosine_normalized n o w hw
  · rw [ite_eq_right hnm]
    let g (x : ℝ) := wickVertexCubePhysicalCosine n o w x * wickVertexCubePhysicalCosine m o w x
    change (∫ x in o..o+w, g x) = 0
    have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) g w o
    simp only [mul_zero, mul_one, add_zero, smul_eq_mul] at h
    rw [← h]
    have hArg (x : ℝ) : (o + w * x - o) / w = x := by field_simp; ring
    simp only [g, wickVertexCubePhysicalCosine, hArg]
    simp_rw [mul_mul_mul_comm (relativeEntry_wickShellCosineNormal n / Real.sqrt w) _
      (relativeEntry_wickShellCosineNormal m / Real.sqrt w)]
    rw [intervalIntegral.integral_const_mul, wickVertexCubeCosine_integral_offDiagonal _ _ hnm,
      mul_zero, mul_zero]

private theorem wickVertexCubeNormalizedMode_product (w : ℝ) (i : Axis → ℤ)
    (n : Axis → ℕ) (q : Axis → ℝ) (hw : 0 < w) :
    relativeEntry_wickShell_normalizedMode (fun _ : Axis => w) n (fun a => q a / w - i a) =
      ∏ a, (wickVertexCubePhysicalCosine (n a) (w * i a) w (q a) : ℂ) := by
  simp only [relativeEntry_wickShell_normalizedMode, relativeEntry_wickShell_modeFactor,
    Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  apply Fintype.prod_congr
  intro a
  have hArg : (q a - w * i a) / w = q a / w - i a := by
    rw [sub_div, mul_comm w, mul_div_cancel_right₀ _ hw.ne']
  rw [wickVertexCubePhysicalCosine, hArg, Complex.ofReal_mul]
  rfl

/-- The product cosine basis has the exact Kronecker pairing on each physical
half-open cell, including the side-length Jacobian. -/
theorem wickVertexCubeNormalizedMode_pair {w : ℝ} (hw : 0 < w) (i : Axis → ℤ) (n m : Axis → ℕ) :
    (∫ k in wickVertexHalfOpenCube w i, conj (relativeEntry_wickShell_normalizedMode
      (fun _ : Axis => w) n (fun a => k a / w - i a)) *
      relativeEntry_wickShell_normalizedMode (fun _ : Axis => w) m (fun a => k a / w - i a)) =
      if n = m then 1 else 0 := by
  let I (a : Axis) := Ico (w * (i a : ℝ)) (w * (i a + 1))
  let F (a : Axis) (x : ℝ) :=
    ((wickVertexCubePhysicalCosine (n a) (w * i a) w x *
      wickVertexCubePhysicalCosine (m a) (w * i a) w x : ℝ) : ℂ)
  have hF (a : Axis) : (∫ x in I a, F a x) = if n a = m a then 1 else 0 := by
    have hEnd : w * ((i a : ℝ) + 1) = w * i a + w := by ring
    have hDir : w * (i a : ℝ) ≤ w * i a + w := le_add_of_nonneg_right hw.le
    dsimp only [I]
    rw [hEnd, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hDir]
    dsimp only [F]
    rw [intervalIntegral.integral_ofReal, wickVertexCubePhysicalCosine_pair _ _ _ _ hw]
    split <;> simp
  have hSet : wickVertexHalfOpenCube w i = WithLp.ofLp ⁻¹' univ.pi I := by
    ext q
    simp [wickVertexHalfOpenCube, I]
  have hInt (k : Space3) :
      conj (relativeEntry_wickShell_normalizedMode (fun _ : Axis => w) n (fun a => k a / w - i a)) *
        relativeEntry_wickShell_normalizedMode (fun _ : Axis => w) m (fun a => k a / w - i a) =
        ∏ a, F a (k a) := by
    rw [wickVertexCubeNormalizedMode_product w i n k.ofLp hw,
      wickVertexCubeNormalizedMode_product w i m k.ofLp hw, map_prod]
    simp only [Complex.conj_ofReal, ← Finset.prod_mul_distrib, F, Complex.ofReal_mul]
  simp_rw [hInt]
  rw [hSet]
  have hE := (PiLp.continuous_ofLp 2 (fun _ : Axis => ℝ)).measurableEmbedding (WithLp.ofLp_injective 2)
  rw [(PiLp.volume_preserving_ofLp Axis).setIntegral_preimage_emb hE
    (fun x => ∏ a, F a (x a)) (univ.pi I)]
  change (∫ x, ∏ a, F a (x a) ∂(Measure.pi fun _ : Axis => volume).restrict (univ.pi I)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  change (∏ a : Axis, ∫ x in I a, F a x) = _
  simp only [hF, Finset.prod_boole, Finset.mem_univ, forall_const, ← funext_iff]

end QG.Scalar.Fields
