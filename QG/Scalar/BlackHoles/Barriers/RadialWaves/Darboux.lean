import QG.Scalar.BlackHoles.Barriers.RadialWaves.DarbouxFactor

/-! The Darboux map preserves the incoming and outgoing amplitudes and twists the reflected one. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

private theorem hasDerivAt_scaled_cis (a : ℂ) (z u : ℝ) :
    HasDerivAt (fun x => a * cis (z * x)) (Complex.I * z * (a * cis (z * u))) u := by
  simpa only [mul_left_comm, mul_assoc] using (hasDerivAt_cis z u).const_mul a

private theorem plane_sum_bounded (D : Filter ℝ) (z : ℝ) (a b : ℂ) :
    IsBoundedUnder (· ≤ ·) D (norm ∘ fun u => a * cis (z * u) + b * cis (-z * u)) := by
  refine isBoundedUnder_of ⟨‖a‖ + ‖b‖, ?_⟩
  intro u
  simpa only [Function.comp_apply, norm_mul, norm_cis, mul_one] using
    norm_add_le (a * cis (z * u)) (b * cis (-z * u))

private theorem asymptote_darboux {χ g W : Wave} {d z : ℝ} {D : Filter ℝ} {a b : ℂ}
    (hχ : Differentiable ℝ χ) (hW : Tendsto W D (𝓝 (d : ℂ)))
    (hg : ∀ u, g u = deriv χ u + W u * χ u)
    (hdg : ∀ u, HasDerivAt g (W u * g u - ((z : ℂ) ^ 2 + (d : ℂ) ^ 2) * χ u) u)
    (ha : asymptote χ z D a b) :
    asymptote g z D (((d : ℂ) + Complex.I * z) * a) (((d : ℂ) - Complex.I * z) * b) := by
  let ξ : ℂ := Complex.I * z
  let K : ℂ := (z : ℂ) ^ 2 + (d : ℂ) ^ 2
  let p : Wave := fun u => a * cis (z * u)
  let q : Wave := fun u => b * cis (-z * u)
  let P : Wave := fun u => ((d : ℂ) + ξ) * a * cis (z * u)
  let Q : Wave := fun u => ((d : ℂ) - ξ) * b * cis (-z * u)
  let e : Wave := fun u => χ u - p u - q u
  let E : Wave := fun u => g u - P u - Q u
  change Tendsto e D (𝓝 0) ∧ Tendsto (deriv e) D (𝓝 0) at ha
  change Tendsto E D (𝓝 0) ∧ Tendsto (deriv E) D (𝓝 0)
  have hp (u : ℝ) : HasDerivAt p (ξ * p u) u := hasDerivAt_scaled_cis a z u
  have hq (u : ℝ) : HasDerivAt q (-(ξ * q u)) u := by
    simpa only [ξ, q, Complex.ofReal_neg, mul_neg, neg_mul] using hasDerivAt_scaled_cis b (-z) u
  have hP (u : ℝ) : HasDerivAt P (ξ * P u) u :=
    hasDerivAt_scaled_cis (((d : ℂ) + ξ) * a) z u
  have hQ (u : ℝ) : HasDerivAt Q (-(ξ * Q u)) u := by
    simpa only [ξ, Q, Complex.ofReal_neg, mul_neg, neg_mul] using
      hasDerivAt_scaled_cis (((d : ℂ) - ξ) * b) (-z) u
  have hW₀ : Tendsto (fun u => W u - (d : ℂ)) D (𝓝 0) := by
    simpa only [sub_self] using hW.sub (tendsto_const_nhds (x := (d : ℂ)))
  have he (u : ℝ) : deriv e u = deriv χ u - ξ * p u + ξ * q u := by
    rw [show e = χ - p - q by ext x; simp only [e, Pi.sub_apply]]
    simpa only [sub_neg_eq_add] using (((hχ u).hasDerivAt.sub (hp u)).sub (hq u)).deriv
  have hE (u : ℝ) : E u =
      deriv e u + W u * e u + (W u - (d : ℂ)) * (p u + q u) := by
    rw [he u]
    dsimp only [E, e, P, Q, p, q]
    rw [hg u]
    ring
  have hlimE : Tendsto E D (𝓝 0) := by
    have hWe := hW.mul ha.1
    have hWpq := hW₀.zero_mul_isBoundedUnder_le (plane_sum_bounded D z a b)
    have ht : Tendsto
        (fun u => deriv e u + W u * e u + (W u - (d : ℂ)) * (p u + q u)) D (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero, add_zero] using (ha.2.add hWe).add hWpq
    exact ht.congr (fun u => (hE u).symm)
  have hplane (u : ℝ) :
      ξ * P u - ξ * Q u = (d : ℂ) * (P u + Q u) - K * (p u + q u) := by
    dsimp only [ξ, K, P, Q, p, q]
    linear_combination (z : ℂ)^2 * (a * cis (z * u) + b * cis (-z * u)) * Complex.I_sq
  have hdE (u : ℝ) : deriv E u =
      W u * E u + (W u - (d : ℂ)) * (P u + Q u) - K * e u := by
    have h := (((hdg u).sub (hP u)).sub (hQ u)).deriv
    change deriv E u = W u * g u - K * χ u - ξ * P u - -(ξ * Q u) at h
    rw [h, sub_neg_eq_add]
    dsimp only [E, e]
    linear_combination -(hplane u)
  refine ⟨hlimE, ?_⟩
  have hWE := hW.mul hlimE
  have hWPQ := hW₀.zero_mul_isBoundedUnder_le
    (plane_sum_bounded D z (((d : ℂ) + ξ) * a) (((d : ℂ) - ξ) * b))
  have hKe := (tendsto_const_nhds (x := K)).mul ha.1
  have ht : Tendsto
      (fun u => W u * E u + (W u - (d : ℂ)) * (P u + Q u) - K * e u) D (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, zero_add, sub_zero] using (hWE.add hWPQ).sub hKe
  exact ht.congr (fun u => (hdE u).symm)

private theorem asymptote_const_mul {f : Wave} {z : ℝ} {D : Filter ℝ} {a b : ℂ}
    (h : asymptote f z D a b) (c : ℂ) :
    asymptote (fun u => c * f u) z D (c * a) (c * b) := by
  let e : Wave := fun u => f u - a * cis (z * u) - b * cis (-z * u)
  change Tendsto e D (𝓝 0) ∧ Tendsto (deriv e) D (𝓝 0) at h
  have he : (fun u => c * f u - (c * a) * cis (z * u) - (c * b) * cis (-z * u)) =
      fun u => c * e u := by
    funext u
    dsimp only [e]
    ring
  unfold asymptote
  simp only [he, deriv_const_mul_field']
  exact ⟨by simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul h.1,
    by simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul h.2⟩

theorem polarJost_wave {l : ℕ} {z : ℝ} (hl : 2 ≤ l) (hz : 0 < z) (f : Jost .odd l z) :
    ∃ g : Jost .polar l z, g.A = f.A ∧ g.B = f.B * twist l z ∧
      g.χ = fun u => ((darbouxConstant l : ℂ) + Complex.I * z)⁻¹ *
        (deriv f.χ u + (darbouxW l u : ℂ) * f.χ u) := by
  let d := darbouxConstant l
  let W : Wave := fun u => darbouxW l u
  let W' : Wave := fun u => darbouxWDeriv l u
  let K : ℂ := (z : ℂ)^2 + (d : ℂ)^2
  let c : ℂ := ((d : ℂ) + Complex.I * z)⁻¹
  let g₀ : Wave := fun u => deriv f.χ u + W u * f.χ u
  let g : Wave := fun u => c * g₀ u
  have hf := f.equation.1
  have hf₁ : ContDiff ℝ 1 f.χ := hf.of_le (by decide)
  have df := hf.differentiable (by decide)
  have ddf := (hf.deriv' (n := 1)).differentiable one_ne_zero
  have hW (u : ℝ) : HasDerivAt W (W' u) u :=
    (hasDerivAt_darbouxW hl u).ofReal_comp
  have hWs : ContDiff ℝ 1 W :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_darbouxW hl)).of_le (by simp)
  have hodd (u : ℝ) : deriv (deriv f.χ) u = (W u ^ 2 - W' u - K) * f.χ u := by
    have h := f.equation.2 (radius u) (radius_gt u)
    dsimp only at h
    rw [tortoise_radius, show 2 = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one, radialV_odd_darboux hl] at h
    simp only [Complex.ofReal_sub, Complex.ofReal_pow] at h
    change -(deriv (deriv f.χ) u) + (W u ^ 2 - W' u - (d : ℂ)^2) * f.χ u =
      (z : ℂ)^2 * f.χ u at h
    dsimp only [K]
    linear_combination -h
  have hd₀ (u : ℝ) : HasDerivAt g₀ (W u * g₀ u - K * f.χ u) u := by
    have h := (ddf u).hasDerivAt.add ((hW u).mul (df u).hasDerivAt)
    rw [hodd u] at h
    convert h using 1
    dsimp only [g₀]
    ring
  have hg₁ : ContDiff ℝ 1 g₀ :=
    (hf.deriv' (n := 1)).add (hWs.mul hf₁)
  have hderiv₀ : deriv g₀ = W * g₀ - (fun u => K * f.χ u) := by
    ext u
    simpa only [Pi.sub_apply, Pi.mul_apply] using (hd₀ u).deriv
  have hg₂ : ContDiff ℝ 2 g₀ := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hd₀ u).differentiableAt, by simp, ?_⟩
    rw [hderiv₀]
    exact (hWs.mul hg₁).sub (contDiff_const.mul hf₁)
  have hpole (u : ℝ) : deriv (deriv g₀) u = (W u ^ 2 + W' u - K) * g₀ u := by
    have h := ((hW u).mul (hd₀ u)).sub ((df u).hasDerivAt.const_mul K)
    rw [hderiv₀, h.deriv]
    dsimp only [g₀]
    ring
  have heq (u : ℝ) :
      -iteratedDeriv 2 g u + radialV .polar l (radius u) * g u = (z : ℂ)^2 * g u := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    change -deriv (deriv (fun u => c * g₀ u)) u +
      (radialV .polar l (radius u) : ℂ) * (c * g₀ u) = (z : ℂ)^2 * (c * g₀ u)
    rw [deriv_const_mul_field', deriv_const_mul_field, hpole, radialV_polar_darboux hl]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]
    change -(c * ((W u ^ 2 + W' u - K) * g₀ u)) +
      (W u ^ 2 + W' u - (d : ℂ)^2) * (c * g₀ u) = (z : ℂ)^2 * (c * g₀ u)
    dsimp only [K]
    ring
  have hWa : Tendsto W atBot (𝓝 (d : ℂ)) :=
    (Complex.continuous_ofReal.tendsto d).comp (darbouxW_limit hl).1
  have hWb : Tendsto W atTop (𝓝 (d : ℂ)) :=
    (Complex.continuous_ofReal.tendsto d).comp (darbouxW_limit hl).2
  have hcancel : c * ((d : ℂ) + Complex.I * z) = 1 :=
    inv_mul_cancel₀ (darbouxDenominator_ne l hz)
  have hplus (a : ℂ) : c * (((d : ℂ) + Complex.I * z) * a) = a := by
    rw [← mul_assoc, hcancel, one_mul]
  have hminus (b : ℂ) : c * (((d : ℂ) - Complex.I * z) * b) = b * twist l z := by
    rw [twist_eq_darboux, div_eq_mul_inv]
    dsimp only [c, d]
    ring
  have hin : asymptote g z atBot 1 0 := by
    have h := asymptote_const_mul (asymptote_darboux df hWa (fun _ => rfl) hd₀ f.inWave) c
    simpa only [hplus, hminus, zero_mul] using h
  have hout : asymptote g z atTop f.A (f.B * twist l z) := by
    have h := asymptote_const_mul (asymptote_darboux df hWb (fun _ => rfl) hd₀ f.outWave) c
    simpa only [hplus, hminus] using h
  refine ⟨⟨g, f.A, f.B * twist l z, ⟨contDiff_const.mul hg₂, ?_⟩, hin, hout, ?_⟩, rfl, rfl, rfl⟩
  · intro r hr
    simpa only [radius_tortoise hr] using heq (tortoise r)
  · simpa only [norm_mul, norm_twist l hz, mul_one] using f.flux

theorem polarJost {l : ℕ} {z : ℝ} (hl : 2 ≤ l) (hz : 0 < z) (f : Jost .odd l z) :
    ∃ g : Jost .polar l z, g.A = f.A ∧ g.B = f.B * twist l z := by
  obtain ⟨g, hA, hB, _⟩ := polarJost_wave hl hz f
  exact ⟨g, hA, hB⟩

end QG.Scalar.Barriers
