import QG.Scalar.BlackHoles.Barriers.RadialWaves.TaperCoefficients

/-! The scalar static solution r/2 is a global supersolution even after
tapering. The plane-wave Wronskian removes the frequency from the
comparison. In particular no exponential loss in 1/k is necessary. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.BH
open scoped Topology

namespace QG.Scalar.Barriers

private theorem norm_fence {f g : Wave} {B C : ℝ → ℝ} {x a b : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hB : ∀ t, HasDerivAt B (C t) t)
    (ha : Tendsto (fun t => ‖f t‖) atBot (𝓝 a)) (hb : Tendsto B atBot (𝓝 b))
    (h : ∀ t ≤ x, ‖g t‖ ≤ C t) : ‖f x‖ ≤ B x + (a - b) := by
  apply ge_of_tendsto ((ha.sub hb).const_add (B x))
  filter_upwards [eventually_le_atBot x] with u hu
  have hd (t : ℝ) := (hB t).add_const (‖f u‖ - B u)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).hasDerivWithinAt) (by simp) hd
    (fun t ht => h t ht.2.le) (right_mem_Icc.mpr hu)

private def outgoingPlane (k : ℝ) := planeField k 1 0

private theorem outgoingPlane_asymptote (k : ℝ) (D : Filter ℝ) :
    asymptote (outgoingPlane k) k D 1 0 := by
  simp only [asymptote, outgoingPlane, planeField, add_sub_cancel_left, sub_self, deriv_const']
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

private theorem outgoingPlane_deriv (k t : ℝ) :
    HasDerivAt (outgoingPlane k) (Complex.I * k * outgoingPlane k t) t := by
  simpa only [outgoingPlane, planeField, planeVelocity, zero_mul, add_zero, sub_zero] using
    planeField_deriv k t 1 0

private theorem outgoingPlane_norm (k t : ℝ) : ‖outgoingPlane k t‖ = 1 := by
  simp [outgoingPlane, planeField, norm_cis]

private theorem outgoingPlane_second (k t : ℝ) :
    HasDerivAt (deriv (outgoingPlane k)) (-((k : ℂ)^2) * outgoingPlane k t) t := by
  rw [show deriv (outgoingPlane k) = fun x => Complex.I * k * outgoingPlane k x from
    funext fun x => (outgoingPlane_deriv k x).deriv]
  convert (outgoingPlane_deriv k t).const_mul (Complex.I * k) using 1
  linear_combination -(k:ℂ)^2 * outgoingPlane k t * Complex.I_sq

private theorem incoming_norm {k : ℝ} {f : Wave} (hi : asymptote f k atBot 1 0) :
    Tendsto (fun t => ‖f t‖) atBot (𝓝 1) := by
  have h : Tendsto (fun t => ‖f t - cis (k*t)‖) atBot (𝓝 0) := by
    simpa using hi.1.norm
  have hh : Tendsto (fun t => ‖f t‖ - 1) atBot (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall fun t => ?_) h
    simpa only [norm_cis, Real.norm_eq_abs] using abs_norm_sub_norm_le (f t) (cis (k*t))
  simpa using hh.add_const 1

private def lapse (t : ℝ) := 1 - 2 / radius t

private theorem lapse_deriv (t : ℝ) :
    HasDerivAt lapse (radialV .scalar 0 (radius t) * radius t) t := by
  have hr : 0 < radius t := lt_trans (by norm_num) (radius_gt t)
  unfold lapse
  convert! ((hasDerivAt_const t (2:ℝ)).div (hasDerivAt_radius t) hr.ne').const_sub 1 using 1
  simp only [radialV, Nat.cast_zero, zero_mul, zero_div, zero_add]
  field_simp
  ring

variable {k : ℝ} {V : ℝ → ℝ} {f : Wave}

private theorem bracket_fence (hf : ∀ t, radialGerm V k f t)
    (hv : ∀ t, |V t| ≤ radialV .scalar 0 (radius t))
    (hi : asymptote f k atBot 1 0) {m x : ℝ}
    (hb : ∀ t ≤ x, ‖f t‖ ≤ m * radius t) :
    ‖waveBracket (outgoingPlane k) f x‖ ≤ m * lapse x := by
  have hd (t : ℝ) : HasDerivAt (waveBracket (outgoingPlane k) f)
      (-(outgoingPlane k t * (V t * f t))) t := by
    refine waveBracket_deriv (outgoingPlane_deriv k t).differentiableAt
      (hf t).1 (outgoingPlane_second k t) ?_
    convert (hf t).2 using 1
    ring
  have hl := (waveBracket_limit
    (.of_forall fun t => (outgoingPlane_deriv k t).differentiableAt)
    (.of_forall fun t => (hf t).1) (outgoingPlane_asymptote k atBot) hi).norm
  simp only [mul_zero, zero_mul, sub_zero, norm_zero] at hl
  have hL : Tendsto lapse atBot (𝓝 0) := by
    unfold lapse
    simpa only [Pi.div_apply, div_self (by norm_num : (2:ℝ) ≠ 0), sub_self] using
      (tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x := (2:ℝ))).div tendsto_radius_atBot (by norm_num : (2:ℝ) ≠ 0))
  have hml := hL.const_mul m
  rw [mul_zero] at hml
  have h := norm_fence (x := x) hd (fun t => (lapse_deriv t).const_mul m) hl hml
  simp only [sub_zero, add_zero] at h
  apply h
  intro t ht
  rw [norm_neg, norm_mul, outgoingPlane_norm, one_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_mul (hv t) (hb t ht) (norm_nonneg _) ((abs_nonneg _).trans (hv t))).trans_eq
    (by ring)

private theorem wave_fence (hf : ∀ t, radialGerm V k f t)
    (hv : ∀ t, |V t| ≤ radialV .scalar 0 (radius t))
    (hi : asymptote f k atBot 1 0) {m x : ℝ}
    (hb : ∀ t ≤ x, ‖f t‖ ≤ m * radius t) :
    ‖f x‖ ≤ m * radius x + (1 - m * 2) := by
  let g := fun t => cis (-k*t) * f t
  have hd (t : ℝ) := (hasDerivAt_cis (-k) t).mul (hf t).1.hasDerivAt
  have hnorm (t : ℝ) : ‖g t‖ = ‖f t‖ := by simp [g, norm_cis]
  have hl : Tendsto (fun t => ‖g t‖) atBot (𝓝 1) := by
    simp_rw [hnorm]
    exact incoming_norm hi
  rw [← hnorm]
  apply norm_fence hd (fun t => (hasDerivAt_radius t).const_mul m) hl
    (tendsto_radius_atBot.const_mul m)
  intro t ht
  have hw := bracket_fence hf hv hi (x := t) (fun u hu => hb u (hu.trans ht))
  rw [waveBracket, (outgoingPlane_deriv k t).deriv,
    show Complex.I * k * outgoingPlane k t * f t - outgoingPlane k t * deriv f t =
      -(outgoingPlane k t * (deriv f t - Complex.I * k * f t)) by ring,
    norm_neg, norm_mul, outgoingPlane_norm, one_mul] at hw
  rw [Complex.ofReal_neg,
    show Complex.I * -(k:ℂ) * cis (-k*t) * f t + cis (-k*t) * deriv f t =
      cis (-k*t) * (deriv f t - Complex.I * k * f t) by ring,
    norm_mul, norm_cis, one_mul]
  exact hw

/-- Sharp static comparison for every potential dominated by the scalar
monopole barrier, at any real frequency. -/
theorem monopole_static_bound (hf : ∀ t, radialGerm V k f t)
    (hv : ∀ t, |V t| ≤ radialV .scalar 0 (radius t))
    (hi : asymptote f k atBot 1 0) (x : ℝ) : ‖f x‖ ≤ 1/2 * radius x := by
  have hr (t : ℝ) : 0 < radius t := lt_trans (by norm_num) (radius_gt t)
  let u := fun t => ‖f t‖ / radius t
  have hu : Continuous u := (continuous_iff_continuousAt.mpr
    (fun t => (hf t).1.continuousAt)).norm.div continuous_radius (fun t => (hr t).ne')
  have hl : Tendsto u atBot (𝓝 (1/2)) :=
    (incoming_norm hi).div tendsto_radius_atBot (by norm_num)
  by_contra! h
  have hx : 1/2 < u x := (lt_div_iff₀ (hr x)).2 h
  obtain ⟨a, ha⟩ := eventually_atBot.mp ((hl.eventually (gt_mem_nhds hx)).and
    (eventually_le_atBot x))
  obtain ⟨y, hy, hymax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (ha a le_rfl).2) hu.continuousOn
  have hxy : u x ≤ u y := hymax (right_mem_Icc.mpr (ha a le_rfl).2)
  have hm (t : ℝ) (ht : t ≤ y) : ‖f t‖ ≤ u y * radius t := by
    apply (div_le_iff₀ (hr t)).mp
    rcases le_total t a with ha' | ha'
    · exact (ha t ha').1.le.trans hxy
    · exact hymax ⟨ha', ht.trans hy.2⟩
  have hfence := wave_fence hf hv hi hm
  rw [show u y * radius y = ‖f y‖ from div_mul_cancel₀ _ (hr y).ne'] at hfence
  linarith

theorem monopole_reflection_bound (hf : ∀ t, radialGerm V k f t)
    (hv : ∀ t, |V t| ≤ radialV .scalar 0 (radius t))
    (hi : asymptote f k atBot 1 0) {A B : ℂ} (ho : asymptote f k atTop A B)
    (hk : 0 < k) : 4 * k * ‖B‖ ≤ 1 := by
  have hl := (waveBracket_limit
    (.of_forall fun t => (outgoingPlane_deriv k t).differentiableAt)
    (.of_forall fun t => (hf t).1) (outgoingPlane_asymptote k atTop) ho).norm
  have hb (x : ℝ) : ‖waveBracket (outgoingPlane k) f x‖ ≤ 1/2 := by
    refine (bracket_fence hf hv hi (fun t _ => monopole_static_bound hf hv hi t)).trans ?_
    exact mul_le_of_le_one_right (by norm_num)
      (sub_le_self _ (div_nonneg (by norm_num) ((by norm_num : (0:ℝ) < 2).trans (radius_gt x)).le))
  have h := le_of_tendsto hl (.of_forall hb)
  simp only [zero_mul, sub_zero, one_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, Complex.norm_ofNat, mul_one] at h
  linarith

theorem monopole_transmission_bound {A B : ℂ} (hk : 0 < k)
    (hb : 4 * k * ‖B‖ ≤ 1) (hflux : ‖A‖^2 - ‖B‖^2 = 1) :
    16*k^2/(1+16*k^2) ≤ ‖A⁻¹‖^2 := by
  have hp : 0 < ‖A‖^2 := by linarith only [hflux, sq_nonneg ‖B‖]
  rw [norm_inv, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) hp]
  have hs := pow_le_pow_left₀ (by positivity) hb 2
  nlinarith only [hs, congrArg (fun t => 16*k^2*t) hflux]

theorem gamma_monopole_static (F : Barrier) (hk : 0 < k) :
    16*k^2/(1+16*k^2) ≤ Γ F .scalar 0 k := by
  have hs : validMode .scalar 0 := fun h => (h rfl).elim
  obtain ⟨j, hA, _⟩ := F.solutions .scalar 0 hs k hk
  rw [Γ, hA]
  exact monopole_transmission_bound hk (monopole_reflection_bound (jost_germ j)
    (fun t => (abs_of_pos (radialV_radius_pos .scalar 0 hs t)).le) j.inWave j.outWave hk) j.flux

end QG.Scalar.Barriers
