import QG.Scalar.Measurements.Area.Modular.AreaFrameGroundRelative

/-! The normalized quadratic trials of Volume III, sections relative-q and q-dual. -/

noncomputable section

open InnerProductSpace MeasureTheory Set QG.ScalarModel QG.Recognition QG.Witness
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory

variable {H : Hilbert}

/-- The column trial from the physical version of the relative resolvent. -/
def areaColumnTrial (s : ℝ) (b v o : H.E) (X : Op H) : ℝ :=
  2 * (Complex.re ⟪b, X v⟫_ℂ) - ‖X v‖ ^ 2 - s * ‖X.adjoint o‖ ^ 2

private theorem re_inner_twice_le (a b : H.E) : 2 * (Complex.re ⟪a,b⟫_ℂ) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (Complex.re ⟪a,b⟫_ℂ) + ‖b‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) a b
  linarith [sq_nonneg ‖a - b‖]

private theorem re_inner_twice_le_weighted (a b : H.E) {s : ℝ} (hs : 0 < s) :
    2 * (Complex.re ⟪a,b⟫_ℂ) ≤ s * ‖a‖ ^ 2 + s⁻¹ * ‖b‖ ^ 2 := by
  have h := re_inner_twice_le ((s : ℂ) • a) b
  simp only [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow] at h
  calc
    _ = (2 * (s * (Complex.re ⟪a,b⟫_ℂ))) / s := by field_simp
    _ ≤ (s ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2) / s := (div_le_div_iff_of_pos_right hs).2 h
    _ = _ := by field_simp

/-- The pointwise dual bound applies on the literal carrier before taking
the supremum over interval trials. Only the stated commutation is used. -/
theorem areaColumnTrial_dual_le {s : ℝ} (hs : 0 < s) (b v o : H.E)
    (X C : Op H) (hC : Commute C.adjoint X) :
    areaColumnTrial s b v o X ≤ ‖b - C o‖ ^ 2 + s⁻¹ * ‖C.adjoint v‖ ^ 2 := by
  have he (u : H.E) : C.adjoint (X u) = X (C.adjoint u) := congrFun
    (congrArg DFunLike.coe hC.eq) u
  have hp : ⟪C o,X v⟫_ℂ = ⟪X.adjoint o, C.adjoint v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right C o (X v), he,
      ← ContinuousLinearMap.adjoint_inner_left X (C.adjoint v) o]
  have hspl : (Complex.re ⟪b,X v⟫_ℂ) = (Complex.re ⟪b-C o,X v⟫_ℂ) + (Complex.re ⟪X.adjoint o,C.adjoint v⟫_ℂ) := by
    rw [← hp, inner_sub_left, Complex.sub_re, sub_add_cancel]
  rw [areaColumnTrial, hspl]
  linarith [re_inner_twice_le (b-C o) (X v), re_inner_twice_le_weighted (X.adjoint o) (C.adjoint v) hs]

/-- The centered trial operator, in the compact interval variable. -/
def areaCenteredTrial (x : ℝ) (Z : Op H) : Op H :=
  (x : ℂ) • 1 + ((x * (1-x) : ℝ) : ℂ) • Z.adjoint

private theorem centeredTrial_apply (x : ℝ) (Z : Op H) (v : H.E) :
    areaCenteredTrial x Z v = (x : ℂ) • v + ((x * (1-x) : ℝ) : ℂ) • Z.adjoint v := by
  simp only [areaCenteredTrial, add_apply, smul_apply, one_apply_eq_self]

private theorem centeredTrial_adjoint_apply (x : ℝ) (Z : Op H) (o : H.E) :
    (areaCenteredTrial x Z).adjoint o = (x : ℂ) • o + ((x * (1-x) : ℝ) : ℂ) • Z o := by
  change star (areaCenteredTrial x Z) o = _
  simp only [areaCenteredTrial, star_add, star_smul, star_one, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint, Complex.star_def, Complex.conj_ofReal,
    add_apply, smul_apply, one_apply_eq_self]

private theorem norm_add_realScaled (a b : ℝ) (u v : H.E) :
    ‖(a : ℂ) • u + (b : ℂ) • v‖ ^ 2 =
      a^2 * ‖u‖^2 + 2*a*b*(Complex.re ⟪u,v⟫_ℂ) + b^2 * ‖v‖^2 := by
  have hi : RCLike.re ⟪(a : ℂ) • u,(b : ℂ) • v⟫_ℂ =
      a*b*(Complex.re ⟪u,v⟫_ℂ) := by
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
    change Complex.re ((↑(b*a) : ℂ) * ⟪u,v⟫_ℂ) = _
    rw [Complex.re_ofReal_mul, mul_comm b a]
  rw [norm_add_sq (𝕜 := ℂ), hi]
  simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- The compact-parameter operator test equals the centered physical trial
at `s = (1 - x) / x`, before the maximization or the integral. -/
theorem areaColumnTrial_centered (v o : H.E) (hv : ‖v‖ = 1) (ho : ‖o‖ = 1)
    {x : ℝ} (hx : x ≠ 0) (Z : Op H) :
    areaColumnTrial ((1-x)/x) v v o (areaCenteredTrial x Z) - x =
      x * (1-x) * RelativeVariational.operatorTest (Density.pure v hv) (Density.pure o ho) Z x := by
  have hvZ : (Complex.re ⟪v,Z.adjoint v⟫_ℂ) = (Complex.re ⟪v,Z v⟫_ℂ) := by
    rw [ContinuousLinearMap.adjoint_inner_right Z v v, ← inner_conj_symm v (Z v), Complex.conj_re]
  have hl : (Complex.re ⟪v,(Z * Z.adjoint) v⟫_ℂ) = ‖Z.adjoint v‖ ^ 2 := by
    simp only [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hr : (Complex.re ⟪o,(Z.adjoint * Z) o⟫_ℂ) = ‖Z o‖ ^ 2 := by
    simp only [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [RelativeVariational.operatorTest, pureRead]
  rw [hl, hr]
  simp only [areaColumnTrial, centeredTrial_apply, centeredTrial_adjoint_apply, norm_add_realScaled,
    Complex.sub_re, hv, ho, hvZ, inner_add_right, inner_smul_right, Complex.add_re,
    Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  field_simp
  ring


private theorem areaColumnTrial_le_one {s : ℝ} (hs : 0 ≤ s) (v o : H.E)
    (hv : ‖v‖ = 1) (X : Op H) : areaColumnTrial s v v o X ≤ 1 := by
  have h := re_inner_twice_le v (X v)
  rw [hv, one_pow] at h
  unfold areaColumnTrial
  linarith [mul_nonneg hs (sq_nonneg ‖X.adjoint o‖)]

private theorem areaOperatorTest_le_inv (v o : H.E) (hv : ‖v‖ = 1) (ho : ‖o‖ = 1)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (Z : Op H) :
    RelativeVariational.operatorTest (Density.pure v hv) (Density.pure o ho) Z x ≤ 1 / x := by
  have hp : 0 < 1-x := sub_pos.mpr hx.2
  have h := areaColumnTrial_centered v o hv ho hx.1.ne' Z
  have hBound := areaColumnTrial_le_one (div_nonneg hp.le hx.1.le) v o hv (areaCenteredTrial x Z)
  apply (le_div_iff₀ hx.1).mpr
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h, hBound]

/-- The small-resolvent-parameter portion of the original integral is
bounded uniformly for any bounded trial on the same pair of pure columns. -/
theorem areaOperatorTest_small_resolvent (v o : H.E) (hv : ‖v‖ = 1) (ho : ‖o‖ = 1)
    (Z : ℝ → Op H) :
    (∫⁻ x in Ico (1/2 : ℝ) 1, ENNReal.ofReal
      (RelativeVariational.operatorTest (Density.pure v hv) (Density.pure o ho) (Z x) x)) ≤ 1 := by
  calc
    _ ≤ ∫⁻ _ in Ico (1/2 : ℝ) 1, (2 : ℝ≥0∞) := by
      refine lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ico).mono fun x hx => ?_)
      have hx₀ : 0 < x := (by norm_num : (0 : ℝ) < 1/2).trans_le hx.1
      have h := areaOperatorTest_le_inv v o hv ho ⟨hx₀, hx.2⟩ (Z x)
      have h2 : 1 / x ≤ 2 := (div_le_iff₀ hx₀).mpr (by linarith [hx.1])
      exact (ENNReal.ofReal_le_ofReal (h.trans h2)).trans_eq (by norm_num)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico,
        show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num


/-- A commutant comparison bounds the large-resolvent part of the test.
The integrability obligation is the weighted approximation of the two
physical columns, in Lebesgue measure on the compact interval. -/
theorem areaOperatorTest_le_of_commutant_error (v o : H.E) (hv : ‖v‖ = 1) (ho : ‖o‖ = 1)
    (Z C : ℝ → Op H)
    (hC : ∀ x ∈ Ioo (0 : ℝ) (1/2), Commute (C x).adjoint (Z x).adjoint) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal
      (RelativeVariational.operatorTest (Density.pure v hv) (Density.pure o ho) (Z x) x))
    ≤ 1 + ∫⁻ x in Ioo (0 : ℝ) (1/2),
      ENNReal.ofReal ((‖v - C x o‖ ^ 2 + (((1-x)/x)⁻¹) * ‖(C x).adjoint v‖ ^ 2) /
        (x * (1-x))) := by
  let f (x : ℝ) := ENNReal.ofReal
    (RelativeVariational.operatorTest (Density.pure v hv) (Density.pure o ho) (Z x) x)
  have hUnion : Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1/2) ∪ Ico (1/2 : ℝ) 1 := by
    ext x
    simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · intro hx
      by_cases h : x < 1/2
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨le_of_not_gt h,hx.2⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans (by norm_num)⟩
      · exact ⟨(by norm_num : (0:ℝ) < 1/2).trans_le h.1,h.2⟩
  have hLarge :
      (∫⁻ x in Ioo (0 : ℝ) (1/2), f x) ≤
        ∫⁻ x in Ioo (0 : ℝ) (1/2),
          ENNReal.ofReal ((‖v - C x o‖ ^ 2 + (((1-x)/x)⁻¹) * ‖(C x).adjoint v‖ ^ 2) /
            (x * (1-x))) := by
    refine lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun x hx => ?_)
    have hx₁ : x < 1 := hx.2.trans (by norm_num)
    have hx' : 0 < 1 - x := sub_pos.mpr hx₁
    have hComm : Commute (C x).adjoint (areaCenteredTrial x (Z x)) :=
      ((Commute.one_right (C x).adjoint).smul_right (x : ℂ)).add_right
        ((hC x hx).smul_right ((x*(1-x) : ℝ) : ℂ))
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (mul_pos hx.1 hx')).mpr
    have h := areaColumnTrial_centered v o hv ho hx.1.ne' (Z x)
    have hb := areaColumnTrial_dual_le (div_pos hx' hx.1) v v o _ (C x) hComm
    nlinarith only [h, hb, hx.1]
  change (∫⁻ x in Ioo (0 : ℝ) 1, f x) ≤ _
  rw [hUnion, add_comm]
  exact (lintegral_union_le f _ _).trans (add_le_add hLarge
    (areaOperatorTest_small_resolvent v o hv ho Z))


/-- The same finite commutant approximation budget controls every
restriction of the actual two pure columns on the interval frames. -/
theorem frameRelative_le_of_commutant_error {M : Algebra H} (F : Corners H M)
    (v o : H.E) (hv : ‖v‖ = 1) (ho : ‖o‖ = 1)
    (r s : ∀ n, State (F.space n))
    (hr : Restriction F (Density.pure v hv) r) (hs : Restriction F (Density.pure o ho) s)
    (C : ℝ → Op H)
    (hC : ∀ x ∈ Ioo (0 : ℝ) (1/2), ∀ T ∈ M, Commute (C x).adjoint T.adjoint)
    (E : ℝ≥0∞)
    (hE : (∫⁻ x in Ioo (0 : ℝ) (1/2),
      ENNReal.ofReal ((‖v - C x o‖ ^ 2 + (((1-x)/x)⁻¹) * ‖(C x).adjoint v‖ ^ 2) /
        (x * (1-x)))) ≤ E)
    (n : ℕ) : relative (r n) (s n) ≤ 1 + E := by
  refine frameRelative_le_of_interval_tests F _ _ r s hr hs _ (fun Z hZ => ?_) n
  exact (areaOperatorTest_le_of_commutant_error v o hv ho Z C
    (fun x hx => hC x hx (Z x) (hZ x))).trans (add_le_add le_rfl hE)

end QG.Scalar.Laboratory
