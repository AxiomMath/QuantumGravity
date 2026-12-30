import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedLogLaw

/-! Differentiation of exponential spectral orbits on bounded spectral support. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

variable {H : Hilbert}

/-- The positive steps along which the bounded exponential orbits are differentiated. -/
def occupationDerivativeStep (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem occupationDerivativeStep_pos (j : ℕ) : 0 < occupationDerivativeStep j := by
  unfold occupationDerivativeStep
  positivity

theorem occupationDerivativeStep_tendsto :
    Tendsto occupationDerivativeStep atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem scaled_exp_error (x t : ℝ) (ht : 0 < t) (hx : |t*x| ≤ 1) :
    |(Real.exp (t*x) - 1) / t - x| ≤ t * |x|^2 := by
  calc
    _ = |(Real.exp (t*x) - 1 - t*x) / t| := by
      congr 1
      field_simp
    _ = |Real.exp (t*x) - 1 - t*x| / t := by rw [abs_div, abs_of_pos ht]
    _ ≤ |t*x|^2 / t := by
      apply div_le_div_of_nonneg_right _ ht.le
      simpa only [Real.norm_eq_abs] using Real.norm_exp_sub_one_sub_id_le hx
    _ = _ := by rw [abs_mul, abs_of_pos ht]; field_simp

private theorem scaled_exp_tendsto (x : ℝ) :
    Tendsto (fun j => (Real.exp (occupationDerivativeStep j*x) - 1) / occupationDerivativeStep j)
      atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have he : ∀ᶠ j in atTop, occupationDerivativeStep j * |x| ≤ 1 :=
    (occupationDerivativeStep_tendsto.mul_const |x|).eventually_le_const (by norm_num)
  have hd : ∀ᶠ j in atTop,
      dist ((Real.exp (occupationDerivativeStep j*x) - 1) / occupationDerivativeStep j) x ≤
        occupationDerivativeStep j * |x|^2 := by
    filter_upwards [he] with j hj
    rw [Real.dist_eq]
    have ht := occupationDerivativeStep_pos j
    exact scaled_exp_error x _ ht (by rwa [abs_mul, abs_of_pos ht])
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hd
    (by simpa only [zero_mul] using occupationDerivativeStep_tendsto.mul_const (|x|^2))

/-- A real spectral symbol bounded on the support of a vector has a
maximal graph output on that vector. -/
private theorem boundedLaw_graph (S : Spectrum H) {f : ℝ → ℝ} (hf : Measurable f)
    {v : H.E} {B : ℝ} (hB : ∀ᵐ x ∂S.law v, |f x| ≤ B) :
    ∃ b, Graph (S.mult (fun x => (f x : ℂ))) v b := by
  let := S.finite v
  have hfc : Measurable (fun x => (f x : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
  refine graphExists.mp ((S.domain _ hfc _).mpr ?_)
  apply (integrable_const (B ^ 2)).mono' (hfc.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [hB] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hx 2

/-- The strong difference quotients of the exact spectral exponential
orbit converge to the maximal spectral graph of its frequency. -/
theorem boundedSpectralOrbit_derivative (S : Spectrum H) {f : ℝ → ℝ} (hf : Measurable f)
    {v : H.E} {B : ℝ} (hB : ∀ᵐ x ∂S.law v, |f x| ≤ B)
    (u : ℕ → H.E)
    (hu : ∀ j, Graph (S.mult (fun x => (Real.exp (occupationDerivativeStep j * f x) : ℂ))) v (u j)) :
    ∃ b, Graph (S.mult (fun x => (f x : ℂ))) v b ∧
      Tendsto (fun j => (((occupationDerivativeStep j)⁻¹ : ℝ) : ℂ) • (u j - v)) atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := boundedLaw_graph S hf hB
  let d (j : ℕ) (x : ℝ) : ℂ := ((Real.exp (occupationDerivativeStep j * f x) - 1) /
    occupationDerivativeStep j : ℝ)
  have hfc : Measurable (fun x => (f x : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
  have hd (j : ℕ) : Measurable (d j) := by unfold d; fun_prop
  have hgraph (j : ℕ) : Graph (S.mult (d j)) v
      ((((occupationDerivativeStep j)⁻¹ : ℝ) : ℂ) • (u j - v)) := by
    have hExp : Measurable (fun x => (Real.exp (occupationDerivativeStep j * f x) : ℂ)) := by fun_prop
    have hSub := graphAdd hExp (by fun_prop) (hu j) (graphConst S v (-1))
    have h := graphSmul (hExp.add measurable_const) hSub ((occupationDerivativeStep j)⁻¹ : ℝ)
    have he : (((occupationDerivativeStep j)⁻¹ : ℝ) : ℂ) •
        ((fun x => (Real.exp (occupationDerivativeStep j * f x) : ℂ)) + fun _ => (-1 : ℂ)) = d j := by
      funext x
      simp [d, division_def, sub_eq_add_neg]
      ring
    simpa only [he, neg_one_smul, sub_eq_add_neg] using h
  let := S.finite v
  refine ⟨b,hb,graphDominated hfc hd hgraph hb (integrable_const ((B ^ 2) ^ 2)) ?_ ?_⟩
  · have hSmall : ∀ᶠ j in atTop,
        occupationDerivativeStep j * B ≤ 1 ∧ occupationDerivativeStep j ≤ 1 :=
      ((occupationDerivativeStep_tendsto.mul_const B).eventually_le_const (by norm_num)).and
        (occupationDerivativeStep_tendsto.eventually_le_const (by norm_num))
    filter_upwards [hSmall] with j hj
    filter_upwards [hB] with x hx
    have ht := occupationDerivativeStep_pos j
    have htx : |occupationDerivativeStep j * f x| ≤ 1 := by
      rw [abs_mul, abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left hx ht.le).trans hj.1
    simp only [d, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (scaled_exp_error _ _ ht htx).trans
      (mul_le_of_le_one_left (sq_nonneg _) hj.2 |>.trans
        (pow_le_pow_left₀ (abs_nonneg _) hx 2))
  · exact ae_of_all _ fun x => (Complex.continuous_ofReal.tendsto _).comp (scaled_exp_tendsto (f x))

end QG.Scalar.Laboratory.Enlargement
