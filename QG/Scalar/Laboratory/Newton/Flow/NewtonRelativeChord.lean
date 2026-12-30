import QG.Scalar.Geometry.Dirichlet.RelativeSlope

/-! Taylor bounds from Hessian estimates along a single chord. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open private remainder_eq_half from QG.Scalar.Geometry.Dirichlet.RelativeSlope

set_option autoImplicit false

/-- Chordwise Hessian estimates bound the relative energy, the Taylor
remainder in a reference direction, and the gradient change on a defect.
The control function can measure directions in a weaker norm. -/
theorem newton_relative_chord {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F N : V → ℝ) (p q b r : V) (K : ℝ) :
    let d := p - q
    let D := fderiv ℝ F
    let A := fderiv ℝ D
    (∀ t ∈ Icc (0 : ℝ) 1,
      let x := q + t • d
      DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ D x ∧
        ((N d)^2 ≤ A x d d ∧ A x d d ≤ 4 * (N d)^2) ∧
        |A x d b - A q b d| ≤ K * (N d)^2 ∧ |A x d r| ≤ 4 * (N d) * N r) →
      (N d)^2 / 2 ≤ F p - F q - D q d ∧ F p - F q - D q d ≤ 2 * (N d)^2 ∧
      |D p b - D q b - A q b d| ≤ K * (N d)^2 ∧ |D p r - D q r| ≤ 4 * (N d) * N r := by
  intro d D A h
  let chord (t : ℝ) := q + t • d
  have h₀ : chord 0 = q := by simp [chord]
  have h₁ : chord 1 = p := by
    simp only [chord, one_smul, d]
    abel
  have hLine (t : ℝ) : HasDerivAt chord d t := by
    simpa only [chord, one_smul] using ((hasDerivAt_id' t).smul_const d).const_add q
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => F (chord s)) (D (chord t) d) t :=
    (h t ht).1.hasFDerivAt.comp_hasDerivAt_of_eq t (hLine t) rfl
  have hEval (v : V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => D (chord s) v) (A (chord t) d v) t := by
    have hD : HasDerivAt (fun s => D (chord s)) (A (chord t) d) t :=
      (h t ht).2.1.hasFDerivAt.comp_hasDerivAt_of_eq t (hLine t) rfl
    simpa only [map_zero, add_zero] using hD.clm_apply (hasDerivAt_const t v)
  obtain ⟨t, ht, hRem⟩ := remainder_eq_half hF (hEval d)
  rw [h₀, h₁] at hRem
  have hDiag : (N d)^2 ≤ A (chord t) d d ∧ A (chord t) d d ≤ 4 * (N d)^2 :=
    (h t (Ioo_subset_Icc_self ht)).2.2.1
  have hMean (v : V) (a M : ℝ)
      (hBound : ∀ t ∈ Icc (0 : ℝ) 1, |A (chord t) d v - a| ≤ M) :
      |D p v - D q v - a| ≤ M := by
    let g (s : ℝ) := D (chord s) v - s * a
    have hg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt g (A (chord s) d v - a) (Icc 0 1) s :=
      ((hEval v s hs).sub (hasDerivAt_mul_const a)).hasDerivWithinAt
    have hStep := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg (fun s hs => by simpa only [Real.norm_eq_abs] using hBound s hs)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa only [g, h₀, h₁, zero_mul, one_mul, sub_zero, norm_one, mul_one, Real.norm_eq_abs,
      sub_right_comm] using hStep
  refine ⟨by linarith only [hRem, hDiag.1], by linarith only [hRem, hDiag.2], ?_, ?_⟩
  · exact hMean b (A q b d) (K * (N d)^2) fun t ht => (h t ht).2.2.2.1
  · simpa only [sub_zero] using hMean r 0 (4 * (N d) * N r)
      (fun t ht => by simpa only [sub_zero] using (h t ht).2.2.2.2)

end QG.Scalar.Laboratory
