import QG.Scalar.BlackHoles.Barriers.RadialWaves.Flux

/-! The allowed-tail energy and its plane-wave limits. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

def tailEnergy (V : ℝ → ℝ) (χ : Wave) (z u : ℝ) : ℝ :=
  ‖deriv χ u‖ ^ 2 + (z ^ 2 - V u) * ‖χ u‖ ^ 2

theorem hasDerivAt_jost_deriv {V : ℝ → ℝ} {χ : Wave} {z : ℝ}
    (hχ : ContDiff ℝ 2 χ)
    (hEq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u) (u : ℝ) :
    HasDerivAt (deriv χ) (((V u : ℂ) - (z : ℂ)^2) * χ u) u := by
  have h := hEq u
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
  have hd : deriv (deriv χ) u = ((V u : ℂ) - (z : ℂ)^2) * χ u := by linear_combination -h
  rw [← hd]
  exact ((hχ.deriv' (n := 1)).differentiable one_ne_zero u).hasDerivAt

private theorem hasDerivAt_sq_norm_complex {χ : Wave} {χ' : ℂ} {u : ℝ}
    (h : HasDerivAt χ χ' u) :
    HasDerivAt (fun x => ‖χ x‖ ^ 2) (2 * (conj (χ u) * χ').re) u := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u h
  have hd := (hr.mul hr).add (hi.mul hi)
  convert hd using 1
  · ext x
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  · simp only [Function.comp_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.reCLM_apply,
      Complex.imCLM_apply]
    ring

theorem hasDerivAt_tailEnergy {V : ℝ → ℝ} {χ : Wave} {z : ℝ}
    (hχ : ContDiff ℝ 2 χ) (hV : Differentiable ℝ V)
    (hEq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u) (u : ℝ) :
    HasDerivAt (tailEnergy V χ z) (-(deriv V u * ‖χ u‖^2)) u := by
  have hd := hasDerivAt_sq_norm_complex (hasDerivAt_jost_deriv hχ hEq u)
  have hχd := hasDerivAt_sq_norm_complex ((hχ.differentiable (by decide) u).hasDerivAt)
  have hc := ((hasDerivAt_const u (c := z^2)).sub (hV u).hasDerivAt).mul hχd
  convert hd.add hc using 1
  · ext x
    simp only [tailEnergy, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  · have he : ((V u : ℂ) - (z : ℂ)^2) = ((V u - z^2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [he]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Pi.sub_apply, zero_sub, zero_mul, sub_zero]
    ring

private theorem tendsto_sqnorm_add_error {a e : Wave} {D : Filter ℝ}
    (he : Tendsto e D (𝓝 0)) (hb : IsBoundedUnder (· ≤ ·) D (norm ∘ a)) :
    Tendsto (fun u => ‖a u + e u‖^2 - ‖a u‖^2) D (𝓝 0) := by
  have hc : IsBoundedUnder (· ≤ ·) D (fun u => ‖conj (a u)‖) := by
    simpa only [Function.comp_def, Complex.norm_conj] using hb
  have ht := isBoundedUnder_le_mul_tendsto_zero hc he
  have hr : Tendsto (fun u => (conj (a u) * e u).re) D (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto (0 : ℂ)).comp ht
  have hn := he.norm.pow 2
  have hh : Tendsto (fun u => 2 * (conj (a u) * e u).re + ‖e u‖^2) D (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hr).add hn
  refine hh.congr (fun u => ?_)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im]
  ring

/-- The incoming or outgoing asymptote determines the limiting energy without interference terms. -/
theorem tendsto_tailEnergy {V : ℝ → ℝ} {χ : Wave} {z : ℝ} {a b : ℂ} {D : Filter ℝ}
    (hχ : Differentiable ℝ χ) (hV : Tendsto V D (𝓝 0)) (h : asymptote χ z D a b) :
    Tendsto (tailEnergy V χ z) D (𝓝 (2 * z^2 * (‖a‖^2 + ‖b‖^2))) := by
  let p : Wave := fun u => a * cis (z * u)
  let q : Wave := fun u => b * cis (-z * u)
  let w : Wave := fun u => p u + q u
  let v : Wave := fun u => Complex.I * z * (p u - q u)
  let e : Wave := fun u => χ u - p u - q u
  change Tendsto e D (𝓝 0) ∧ Tendsto (deriv e) D (𝓝 0) at h
  have hnp (u : ℝ) : ‖p u‖ = ‖a‖ := by simp [p, norm_cis]
  have hnq (u : ℝ) : ‖q u‖ = ‖b‖ := by simp [q, norm_cis]
  have hχwe (u : ℝ) : χ u = w u + e u := by dsimp only [w, e]; ring
  have hdχ (u : ℝ) : deriv χ u = v u + deriv e u := by
    have hp : HasDerivAt p (Complex.I * z * p u) u := by
      simpa only [p, mul_left_comm, mul_assoc] using (hasDerivAt_cis z u).const_mul a
    have hq : HasDerivAt q (-(Complex.I * z * q u)) u := by
      simpa only [q, Complex.ofReal_neg, mul_neg, neg_mul, mul_left_comm, mul_assoc]
        using (hasDerivAt_cis (-z) u).const_mul b
    have he : deriv e u = deriv χ u - Complex.I * z * p u - -(Complex.I * z * q u) :=
      (((hχ u).hasDerivAt.sub hp).sub hq).deriv
    rw [he]
    dsimp only [v]
    ring
  have hw (u : ℝ) : ‖w u‖ ≤ ‖a‖ + ‖b‖ := by
    simpa only [w, hnp, hnq] using norm_add_le (p u) (q u)
  have hv (u : ℝ) : ‖v u‖ ≤ ‖Complex.I * z‖ * (‖a‖ + ‖b‖) := by
    change ‖Complex.I * z * (p u - q u)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [hnp, hnq] using norm_sub_le (p u) (q u))
      (norm_nonneg _)
  have hχerr : Tendsto (fun u => ‖χ u‖^2 - ‖w u‖^2) D (𝓝 0) := by
    exact (tendsto_sqnorm_add_error h.1 (isBoundedUnder_of ⟨_, hw⟩)).congr
      (fun u => by rw [← hχwe])
  have hdχerr : Tendsto (fun u => ‖deriv χ u‖^2 - ‖v u‖^2) D (𝓝 0) := by
    exact (tendsto_sqnorm_add_error h.2 (isBoundedUnder_of ⟨_, hv⟩)).congr
      (fun u => by rw [← hdχ])
  have hχb : IsBoundedUnder (· ≤ ·) D (norm ∘ fun u => ‖χ u‖^2) := by
    refine ⟨(‖a‖ + ‖b‖ + 1)^2, ?_⟩
    change ∀ᶠ u in D, ‖‖χ u‖^2‖ ≤ (‖a‖ + ‖b‖ + 1)^2
    have he₁ : ∀ᶠ u in D, ‖e u‖ ≤ 1 := by
      have hl := h.1.norm
      rw [norm_zero] at hl
      exact (hl.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hh => hh.le)
    filter_upwards [he₁] with u heu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hχu : ‖χ u‖ ≤ ‖a‖ + ‖b‖ + 1 :=
      calc
        ‖χ u‖ = ‖w u + e u‖ := by rw [← hχwe]
        _ ≤ ‖w u‖ + ‖e u‖ := norm_add_le _ _
        _ ≤ ‖a‖ + ‖b‖ + 1 := add_le_add (hw u) heu
    gcongr
  have hproduct := hV.zero_mul_isBoundedUnder_le hχb
  have hplane (u : ℝ) : ‖v u‖^2 + z^2 * ‖w u‖^2 = 2 * z^2 * (‖a‖^2 + ‖b‖^2) := by
    have hpq : ‖p u - q u‖^2 + ‖p u + q u‖^2 = 2 * (‖p u‖^2 + ‖q u‖^2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    simp only [v, w, norm_mul, Complex.norm_I, Complex.norm_real, one_mul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    rw [← mul_add, hpq, hnp, hnq]
    ring
  have hErr : Tendsto (fun u => (‖deriv χ u‖^2 - ‖v u‖^2) +
      z ^ 2 * (‖χ u‖^2 - ‖w u‖^2) - V u * ‖χ u‖^2) D (𝓝 0) := by
    simpa only [mul_zero, add_zero, sub_zero] using
      (hdχerr.add ((tendsto_const_nhds (x := z^2)).mul hχerr)).sub hproduct
  have hl := (tendsto_const_nhds (x := 2 * z^2 * (‖a‖^2 + ‖b‖^2))).add hErr
  rw [add_zero] at hl
  refine hl.congr (fun u => ?_)
  rw [← hplane u]
  unfold tailEnergy
  ring

theorem left_turning_derivative_sq {V : ℝ → ℝ} {χ : Wave} {z L : ℝ}
    (hχ : ContDiff ℝ 2 χ) (hV : Differentiable ℝ V)
    (hEq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u)
    (hVL : Tendsto V atBot (𝓝 0)) (hin : asymptote χ z atBot 1 0)
    (hmono : MonotoneOn V (Iic L)) (hL : V L = z^2) :
    ‖deriv χ L‖^2 ≤ 2 * z^2 := by
  have hd := hasDerivAt_tailEnergy hχ hV hEq
  have hde : Differentiable ℝ (tailEnergy V χ z) := fun x => (hd x).differentiableAt
  have he : AntitoneOn (tailEnergy V χ z) (Iic L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic _) hde.continuous.continuousOn
      hde.differentiableOn fun x hx => ?_
    have hnon : 0 ≤ deriv V x := by
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
      exact hmono.derivWithin_nonneg
    rw [(hd x).deriv]
    exact neg_nonpos.mpr (mul_nonneg hnon (sq_nonneg _))
  have hl := tendsto_tailEnergy (hχ.differentiable (by decide)) hVL hin
  have hb : tailEnergy V χ z L ≤ 2 * z^2 := by
    apply ge_of_tendsto (by simpa using hl : Tendsto (tailEnergy V χ z) atBot (𝓝 (2 * z^2)))
    filter_upwards [eventually_le_atBot L] with u hu
    exact he hu (mem_Iic.mpr le_rfl) hu
  simpa only [tailEnergy, hL, sub_self, zero_mul, add_zero] using hb

theorem right_energy_le {V : ℝ → ℝ} {χ : Wave} {z R : ℝ} {A B : ℂ}
    (hχ : ContDiff ℝ 2 χ) (hV : Differentiable ℝ V)
    (hEq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u)
    (hVR : Tendsto V atTop (𝓝 0)) (hout : asymptote χ z atTop A B)
    (hmono : AntitoneOn V (Ici R)) :
    tailEnergy V χ z R ≤ 2 * z^2 * (‖A‖^2 + ‖B‖^2) := by
  have hd := hasDerivAt_tailEnergy hχ hV hEq
  have hde : Differentiable ℝ (tailEnergy V χ z) := fun x => (hd x).differentiableAt
  have he : MonotoneOn (tailEnergy V χ z) (Ici R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hde.continuous.continuousOn
      hde.differentiableOn fun x hx => ?_
    have hnon : deriv V x ≤ 0 := by
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
      exact hmono.derivWithin_nonpos
    rw [(hd x).deriv]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hnon (sq_nonneg _))
  have hl := tendsto_tailEnergy (hχ.differentiable (by decide)) hVR hout
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop R] with u hu
  exact he (mem_Ici.mpr le_rfl) hu hu

theorem right_turning_derivative_sq {V : ℝ → ℝ} {χ : Wave} {z R : ℝ} {A B : ℂ}
    (hχ : ContDiff ℝ 2 χ) (hV : Differentiable ℝ V)
    (hEq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u)
    (hVR : Tendsto V atTop (𝓝 0)) (hout : asymptote χ z atTop A B)
    (hmono : AntitoneOn V (Ici R)) (hR : V R = z^2) :
    ‖deriv χ R‖^2 ≤ 2 * z^2 * (‖A‖^2 + ‖B‖^2) := by
  have hb := right_energy_le hχ hV hEq hVR hout hmono
  simpa only [tailEnergy, hR, sub_self, zero_mul, add_zero] using hb

end QG.Scalar.Barriers
