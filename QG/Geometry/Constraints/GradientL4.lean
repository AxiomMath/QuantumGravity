import QG.Geometry.Constraints.Hessian

/-! Weighted first-derivative interpolation for real Schwartz functions. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace LineDeriv

namespace QG.Geometry

open ScalarModel

private def l4 (f : Test) : ℝ := lpNorm f 4 volume

private theorem l4_nonneg (f : Test) : 0 ≤ l4 f := lpNorm_nonneg

private theorem l4_fourth (f : Test) : l4 f ^ 4 = ∫ x, f x ^ 4 := quartic_integral f

private theorem lpNorm_mul_bound {g h : Function3} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (hg : MemLp g p volume) (hh : MemLp h q volume) :
    lpNorm (fun x => g x * h x) r volume ≤ lpNorm g p volume * lpNorm h q volume := by
  change lpNorm (g * h) r volume ≤ lpNorm g p volume * lpNorm h q volume
  have he := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) hg.aestronglyMeasurable hh.aestronglyMeasurable
  simpa only [← toReal_eLpNorm, ENNReal.toReal_mul, smul_eq_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top hh.eLpNorm_ne_top) he

private theorem fourProduct_bound (a b c d : Test) :
    Integrable (fun x => (a x * b x) * (c x * d x)) ∧
      (∫ x, ‖(a x * b x) * (c x * d x)‖) ≤ (l4 a * l4 b) * (l4 c * l4 d) := by
  have : ENNReal.HolderTriple 4 4 2 := holder_four
  have ha := a.memLp 4 volume
  have hb := b.memLp 4 volume
  have hc := c.memLp 4 volume
  have hd := d.memLp 4 volume
  have hab := ha.fun_mul (r := 2) hb
  have hcd := hc.fun_mul (r := 2) hd
  have hall := hab.fun_mul (r := 1) hcd
  refine ⟨memLp_one_iff_integrable.mp hall, ?_⟩
  rw [← lpNorm_one_eq_integral_norm hall.aestronglyMeasurable]
  exact (lpNorm_mul_bound hab hcd).trans
    (mul_le_mul (lpNorm_mul_bound ha hb) (lpNorm_mul_bound hc hd) lpNorm_nonneg
      (mul_nonneg (l4_nonneg a) (l4_nonneg b)))

private def rho (x : Space3) : ℝ := 1 + ‖x‖ ^ 2

private theorem rho_nonneg (x : Space3) : 0 ≤ rho x := by
  unfold rho
  positivity

private theorem rho_temperate : rho.HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const 1).add (Function.hasTemperateGrowth_norm_sq Space3)

private theorem partialD_rho (i : Axis) (x : Space3) : partialD rho i x = 2 * x i := by
  unfold partialD rho
  rw [fderiv_const_add, fderiv_norm_sq]
  simp [axis, EuclideanSpace.inner_single_right]

private theorem partialD_pow_at {g : Function3} {x : Space3} (hg : DifferentiableAt ℝ g x)
    (n : ℕ) (i : Axis) : partialD (fun y => g y ^ n) i x = n * g x ^ (n - 1) * partialD g i x := by
  rw [partialD, (hg.hasFDerivAt.pow n).fderiv]
  simp [partialD, smul_eq_mul, nsmul_eq_mul]

private def weightedFirst (f : Test) (i : Axis) : Test := weightTest 1 (testD i f)

private def weightedSecond (f : Test) (i : Axis) : Test := weightTest 2 (testD i (testD i f))

private theorem weightedFirst_apply (f : Test) (i : Axis) (x : Space3) :
    weightedFirst f i x = Real.sqrt (rho x) * partialD f i x := by
  simp only [weightedFirst, weightTest_apply, rho, Real.rpow_one, testD_apply]

private theorem weightedSecond_apply (f : Test) (i : Axis) (x : Space3) :
    weightedSecond f i x = rho x * partialD (partialD f i) i x := by
  rw [weightedSecond, weightTest_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  change Real.sqrt (rho x) ^ 2 * partialD (partialD f i) i x = _
  rw [Real.sq_sqrt (rho_nonneg x)]

private def gradientFlux (f : Test) (i : Axis) : Test :=
  SchwartzMap.smulLeftCLM ℝ (fun x => rho x ^ 2 * (testD i f x) ^ 2) (testD i f)

private theorem gradientFlux_apply (f : Test) (i : Axis) (x : Space3) :
    gradientFlux f i x = rho x ^ 2 * partialD f i x ^ 3 := by
  rw [gradientFlux, SchwartzMap.smulLeftCLM_apply_apply
    (g := fun y => rho y ^ 2 * (testD i f y) ^ 2)
    ((rho_temperate.pow 2).mul ((testD i f).hasTemperateGrowth.pow 2))]
  simp only [smul_eq_mul, testD_apply]
  ring

private def radialTerm (f : Test) (i : Axis) (x : Space3) : ℝ :=
  rho x * x i * partialD f i x ^ 3 * f x

private def secondTerm (f : Test) (i : Axis) (x : Space3) : ℝ :=
  (f x * weightedFirst f i x) * (weightedFirst f i x * weightedSecond f i x)

private theorem norm_radialTerm_le (f : Test) (i : Axis) (x : Space3) :
    ‖radialTerm f i x‖ ≤ ‖(f x * weightedFirst f i x) *
      (weightedFirst f i x * weightedFirst f i x)‖ := by
  have hi : ‖x i‖ ≤ Real.sqrt (rho x) := (PiLp.norm_apply_le x i).trans
    ((Real.le_sqrt (norm_nonneg _) (rho_nonneg x)).mpr (by unfold rho; linarith))
  simp only [radialTerm, weightedFirst_apply, norm_mul, norm_pow,
    Real.norm_of_nonneg (rho_nonneg x), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    rho x * ‖x i‖ * ‖partialD f i x‖ ^ 3 * ‖f x‖ ≤
        rho x * Real.sqrt (rho x) * ‖partialD f i x‖ ^ 3 * ‖f x‖ := by
      gcongr
      exact rho_nonneg x
    _ = _ := by
      set r := Real.sqrt (rho x)
      have hr : r ^ 2 = rho x := Real.sq_sqrt (rho_nonneg x)
      rw [← hr]
      ring

private theorem integrable_radialTerm (f : Test) (i : Axis) : Integrable (radialTerm f i) := by
  have hg := ((fourProduct_bound f (weightedFirst f i) (weightedFirst f i)
    (weightedFirst f i)).1).norm
  refine hg.mono ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have hd : Continuous (partialD f i) := (testD i f).continuous
    have hr := rho_temperate.1.continuous
    have hx := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (((hr.mul hx).mul (hd.pow 3)).mul f.continuous).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_radialTerm_le f i x

private theorem partialD_gradientFlux_mul (f : Test) (i : Axis) (x : Space3) :
    partialD (gradientFlux f i) i x * f x = 4 * radialTerm f i x + 3 * secondTerm f i x := by
  rw [show ⇑(gradientFlux f i) = fun y => rho y ^ 2 * partialD f i y ^ 3 from
    funext fun y => gradientFlux_apply f i y]
  have hr := rho_temperate.1.differentiable (by simp) x
  have hf : DifferentiableAt ℝ (partialD f i) x := (testD i f).differentiableAt
  rw [partialD_mul (f := fun y => rho y ^ 2) (g := fun y => partialD f i y ^ 3)
    (hr.pow 2) (hf.pow 3),
    partialD_pow_at hr, partialD_pow_at hf, partialD_rho, radialTerm, secondTerm,
    weightedFirst_apply, weightedSecond_apply]
  set r := Real.sqrt (rho x)
  have he : r ^ 2 = rho x := Real.sq_sqrt (rho_nonneg x)
  rw [← he]
  norm_num
  ring

private theorem l4_first_fourth_bound (f : Test) (i : Axis) :
    l4 (weightedFirst f i) ^ 4 ≤
      4 * l4 f * l4 (weightedFirst f i) ^ 3 +
        3 * l4 f * l4 (weightedFirst f i) ^ 2 * l4 (weightedSecond f i) := by
  let g := weightedFirst f i
  let h := weightedSecond f i
  have hr := integrable_radialTerm f i
  have h2 := fourProduct_bound f g g h
  have h3 := fourProduct_bound f g g g
  have hrad : -(∫ x, radialTerm f i x) ≤ (l4 f * l4 g) * (l4 g * l4 g) := by
    rw [← integral_neg]
    refine (integral_mono hr.neg h3.1.norm (fun x => ?_)).trans h3.2
    exact (neg_le_abs _).trans (norm_radialTerm_le f i x)
  have hsecond : -(∫ x, secondTerm f i x) ≤ (l4 f * l4 g) * (l4 g * l4 h) := by
    rw [← integral_neg]
    refine (integral_mono h2.1.neg h2.1.norm (fun x => ?_)).trans h2.2
    exact neg_le_abs _
  have hibp := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := volume) (gradientFlux f i) f (axis i)
  have hd (u : Test) (x : Space3) :
      (∂_{axis i} u) x = partialD u i x :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
  have hf (x : Space3) : gradientFlux f i x * partialD f i x = g x ^ 4 := by
    rw [gradientFlux_apply, show g x = Real.sqrt (rho x) * partialD f i x from
      weightedFirst_apply f i x]
    set r := Real.sqrt (rho x)
    have he : r ^ 2 = rho x := Real.sq_sqrt (rho_nonneg x)
    rw [← he]
    ring
  have hsi : Integrable (secondTerm f i) := h2.1
  simp_rw [hd, hf, partialD_gradientFlux_mul] at hibp
  rw [integral_add (hr.const_mul 4) (hsi.const_mul 3), integral_const_mul, integral_const_mul]
    at hibp
  rw [l4_fourth]
  dsimp [g, h] at *
  nlinarith only [hibp, hrad, hsecond]

private theorem interpolate_of_quartic {X F H ε : ℝ} (hX : 0 ≤ X) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hε : 0 < ε) (hb : X ^ 4 ≤ 4 * F * X ^ 3 + 3 * F * X ^ 2 * H) :
    X ≤ ε * H + (4 + 3 / ε) * F := by
  by_cases hx : X = 0
  · rw [hx]
    positivity
  have hxpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hx)
  have hx2 : X ^ 2 ≤ 4 * F * X + 3 * F * H := by
    apply (mul_le_mul_iff_right₀ (pow_pos hxpos 2)).mp
    nlinarith only [hb]
  have hs : X ^ 2 ≤ 16 * F ^ 2 + 6 * F * H := by
    nlinarith only [hx2, sq_nonneg (X - 4 * F)]
  have hc : 4 ≤ 4 + 3 / ε := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 3) hε]
  have he : 3 ≤ ε * (4 + 3 / ε) := by
    rw [mul_add, mul_div_cancel₀ _ hε.ne']
    linarith
  apply (sq_le_sq₀ hX (by positivity)).mp
  have hc2 : 16 ≤ (4 + 3 / ε) ^ 2 := by
    have he := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 4) (by positivity)).mpr hc
    norm_num at he
    exact he
  nlinarith only [hs, sq_nonneg (ε * H), mul_le_mul_of_nonneg_right hc2 (sq_nonneg F),
    mul_le_mul_of_nonneg_right he (mul_nonneg hF hH)]

/-- Each weighted first derivative has arbitrarily small relative bound against the
weighted second derivative in the same coordinate. -/
theorem gradientL4 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Test) (i : Axis),
      (eLpNorm (fun x => Real.sqrt (1 + ‖x‖ ^ 2) * partialD f i x) 4 volume).toReal ≤
        ε * (eLpNorm (fun x => (1 + ‖x‖ ^ 2) * partialD (partialD f i) i x) 4 volume).toReal +
          C * (eLpNorm f 4 volume).toReal := by
  refine ⟨4 + 3 / ε, by positivity, fun f i => ?_⟩
  have hfirst : ⇑(weightedFirst f i) = fun x => Real.sqrt (rho x) * partialD f i x :=
    funext (weightedFirst_apply f i)
  have hsecond : ⇑(weightedSecond f i) = fun x => rho x * partialD (partialD f i) i x :=
    funext (weightedSecond_apply f i)
  simpa only [l4, ← toReal_eLpNorm, hfirst, hsecond, rho] using
    interpolate_of_quartic (l4_nonneg (weightedFirst f i)) (l4_nonneg f)
      (l4_nonneg (weightedSecond f i)) hε (l4_first_fourth_bound f i)

end QG.Geometry
