import QG.ScalarModel.BlackHoles.Barriers

/-! Volterra iteration on the entire line. The same integrable majorant
controls the iterates for every complex frequency in an open neighbourhood. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open Set Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The local Cauchy bound turns one integrable envelope into a derivative
envelope. Both full-line and truncated integrals use this argument. -/
theorem holomorphic_integral {μ : Measure ℝ} {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℝ → E} {m : ℝ → ℝ} (hm : Integrable m μ)
    (hc : ∀ z ∈ U, Continuous (f z))
    (hd : ∀ t, DifferentiableOn ℂ (fun z => f z t) U)
    (hb : ∀ z ∈ U, ∀ t, ‖f z t‖ ≤ m t) :
    DifferentiableOn ℂ (fun z => ∫ t, f z t ∂μ) U := by
  classical
  intro x hx
  obtain ⟨ε, hε, hu⟩ := Metric.isOpen_iff.mp hU x hx
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have sub (y) (hy : y ∈ ball x r) : closedBall y r ⊆ U := by
    intro z hz
    apply hu
    rw [mem_ball]
    exact (dist_triangle z y x).trans_lt <| by
      have h₁ := mem_closedBall.mp hz
      have h₂ := mem_ball.mp hy
      dsimp [r] at *
      linarith
  let df (z : ℂ) (t : ℝ) := deriv (fun w => f w t) z
  have dm : AEStronglyMeasurable (df x) μ := by
    let g (w : ℂ) (t : ℝ) := if w ∈ U then (w - x)⁻¹ • (f w t - f x t) else 0
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] x) (f := g) ?_ (.of_forall fun t => ?_)
    · intro w
      by_cases hw : w ∈ U
      · simp only [g, ite_eq_left hw]
        exact ((hc w hw).sub (hc x hx)).aestronglyMeasurable.const_smul _
      · simp only [g, ite_eq_right hw]
        exact aestronglyMeasurable_const
    · have h := ((hd t).differentiableAt (hU.mem_nhds hx)).hasDerivAt
      refine (hasDerivAt_iff_tendsto_slope.mp h).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)] with w hw
      simp only [slope_def_module, g, ite_eq_left hw]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := f) (F' := df) (bound := fun t => m t / r) (ball_mem_nhds x hr)
    ?_ ?_ dm ?_ (hm.div_const r) ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [hU.mem_nhds hx] with w hw using (hc w hw).aestronglyMeasurable
  · exact hm.mono' (hc x hx).aestronglyMeasurable (.of_forall (hb x hx))
  · refine .of_forall fun t y hy => Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      hr ((hd t).mono (closure_ball_subset_closedBall.trans (sub y hy))).diffContOnCl ?_
    exact fun w hw => hb w (sub y hy (sphere_subset_closedBall hw)) t
  · exact .of_forall fun t y hy =>
      ((hd t).differentiableAt (hU.mem_nhds (sub y hy (mem_closedBall_self hr.le)))).hasDerivAt

theorem primitive_deriv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {f : ℝ → G} (hi : Integrable f) (hc : Continuous f) (x : ℝ) :
    HasDerivAt (fun t => ∫ u in Iic t, f u) (f x) x := by
  have he (t : ℝ) : (∫ u in Iic t, f u) =
      (∫ u in x..t, f u) + ∫ u in Iic x, f u :=
    sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  rw [funext he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

theorem primitive_limit {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} (hi : Integrable f) :
    Tendsto (fun t => ∫ u in Iic t, f u) atTop (𝓝 (∫ u, f u)) := by
  have h : Tendsto (fun t => ∫ u in Ioi t, f u) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  simpa only [sub_zero] using (h.const_sub (∫ u, f u)).congr'
    (.of_forall fun t => sub_eq_of_eq_add <| by
      simpa only [compl_Iic] using (integral_add_compl (s := Iic t) measurableSet_Iic hi).symm)

/-- The ordered n-fold integral of the scalar envelope. -/
def majorant (m : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∫ t in Iic x, m t) ^ n / n.factorial

variable {m : ℝ → ℝ}

theorem majorant_bound (hi : Integrable m) (hp : ∀ t, 0 ≤ m t) (n : ℕ) (x : ℝ) :
    majorant m n x ≤ (∫ t, m t) ^ n / n.factorial := by
  have h₁ : 0 ≤ ∫ t in Iic x, m t := integral_nonneg hp
  have h₂ : (∫ t in Iic x, m t) ≤ ∫ t, m t :=
    setIntegral_le_integral hi (.of_forall hp)
  unfold majorant
  gcongr

theorem majorant_deriv (hc : Continuous m) (hi : Integrable m) (n : ℕ) (t : ℝ) :
    HasDerivAt (majorant m (n+1)) (m t * majorant m n t) t := by
  have h := ((primitive_deriv hi hc t).pow (n+1)).div_const (↑(n+1).factorial : ℝ)
  unfold majorant
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem majorant_integrable (hc : Continuous m) (hi : Integrable m) (hp : ∀ t, 0 ≤ m t)
    (n : ℕ) : Integrable (fun t => m t * majorant m n t) := by
  have hcont : Continuous (majorant m n) :=
    ((continuous_iff_continuousAt.mpr fun t => (primitive_deriv hi hc t).continuousAt).pow n).div_const _
  refine (hi.mul_const ((∫ t, m t) ^ n / n.factorial)).mono'
    (hc.mul hcont).aestronglyMeasurable (.of_forall fun t => ?_)
  have h₀ : 0 ≤ ∫ u in Iic t, m u := integral_nonneg hp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp t) (by unfold majorant; positivity))]
  exact mul_le_mul_of_nonneg_left (majorant_bound hi hp n t) (hp t)

theorem majorant_step (hc : Continuous m) (hi : Integrable m) (hp : ∀ t, 0 ≤ m t)
    (n : ℕ) (x : ℝ) :
    (∫ t in Iic x, m t * majorant m n t) = majorant m (n+1) x := by
  have hint := majorant_integrable hc hi hp n
  have hlim : Tendsto (majorant m (n+1)) atBot (𝓝 0) := by
    have h : Tendsto (fun t => ∫ u in Iic t, m u) atBot (𝓝 0) :=
      tendsto_integral_Iic_zero tendsto_id
    simpa only [zero_pow (Nat.succ_ne_zero n), zero_div] using!
      (h.pow (n+1)).div_const (↑(n+1).factorial : ℝ)
  simpa only [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun t _ => majorant_deriv hc hi n t) hint.integrableOn hlim

end QG.Scalar.Barriers
