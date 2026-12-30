import QG.ScalarModel.BlackHoles.Barriers

/-! The imaginary current of an asymptotic pair of plane waves. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH Filter
open scoped ComplexConjugate Topology

namespace QG.Scalar.Barriers

theorem hasDerivAt_cis (z u : ℝ) :
    HasDerivAt (fun t => cis (z * t)) (Complex.I * z * cis (z * u)) u := by
  have h := (hasDerivAt_const_mul (x := u) z).ofReal_comp
  simpa only [cis, mul_comm (Complex.exp _)] using (h.const_mul Complex.I).cexp

theorem norm_cis (a : ℝ) : ‖cis a‖ = 1 := by
  rw [cis, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I a

private theorem pair_current (z : ℝ) (p q : ℂ) :
    (conj (p + q) * (Complex.I * z * (p - q))).im = z * (‖p‖ ^ 2 - ‖q‖ ^ 2) := by
  have hcross : (conj q * p).re = (conj p * q).re := by
    calc
      (conj q * p).re = (conj (conj q * p)).re := (Complex.conj_re _).symm
      _ = (conj p * q).re := by simp [mul_comm]
  have hsplit :
      conj (p + q) * (Complex.I * z * (p - q)) =
        Complex.I * (z * (conj p * p - conj q * q + (conj q * p - conj p * q))) := by
    rw [map_add]
    ring
  rw [hsplit, Complex.I_mul_im, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, hcross, sub_self, add_zero,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem current_limit {χ : Wave} {z : ℝ} {D : Filter ℝ} {a b : ℂ}
    (hχ : Differentiable ℝ χ) (h : asymptote χ z D a b) :
    Tendsto (fun u => (conj (χ u) * deriv χ u).im) D (𝓝 (z * (‖a‖ ^ 2 - ‖b‖ ^ 2))) := by
  let p : Wave := fun u => a * cis (z * u)
  let q : Wave := fun u => b * cis (-z * u)
  let v : Wave := fun u => Complex.I * z * (p u - q u)
  let e : Wave := fun u => χ u - p u - q u
  change Tendsto e D (𝓝 0) ∧ Tendsto (deriv e) D (𝓝 0) at h
  have hnpos (u : ℝ) : ‖p u‖ = ‖a‖ := by simp [p, norm_cis]
  have hnneg (u : ℝ) : ‖q u‖ = ‖b‖ := by simp [q, norm_cis]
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
  have hv : IsBoundedUnder (· ≤ ·) D (norm ∘ v) := by
    refine isBoundedUnder_of ⟨‖Complex.I * z‖ * (‖a‖ + ‖b‖), fun u => ?_⟩
    change ‖Complex.I * z * (p u - q u)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [hnpos, hnneg] using norm_sub_le (p u) (q u))
      (norm_nonneg _)
  have hpq : IsBoundedUnder (· ≤ ·) D (fun u => ‖conj (p u + q u)‖) := by
    refine isBoundedUnder_of ⟨‖a‖ + ‖b‖, fun u => ?_⟩
    simpa only [Complex.norm_conj, hnpos, hnneg] using norm_add_le (p u) (q u)
  have hconj : Tendsto (fun u => conj (e u)) D (𝓝 0) := by
    change Tendsto (conj ∘ e) D (𝓝 0)
    simpa only [map_zero] using
      (Complex.continuous_conj.tendsto 0).comp h.1
  have hcrossLeft := hconj.zero_mul_isBoundedUnder_le hv
  have hcrossRight := isBoundedUnder_le_mul_tendsto_zero hpq h.2
  have herror : Tendsto
      (fun u => conj (e u) * v u + conj (p u + q u) * deriv e u + conj (e u) * deriv e u)
      D (𝓝 0) := by
    simpa only [add_zero, zero_mul] using (hcrossLeft.add hcrossRight).add (hconj.mul h.2)
  have herrorIm := (Complex.continuous_im.tendsto 0).comp herror
  have hlim := (tendsto_const_nhds (x := z * (‖a‖ ^ 2 - ‖b‖ ^ 2)) (f := D)).add herrorIm
  rw [Complex.zero_im, add_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun u => ?_)
  have hχu : χ u = p u + q u + e u := by dsimp only [e]; ring
  dsimp only [Function.comp_apply]
  have hprod : conj (χ u) * deriv χ u =
      conj (p u + q u) * v u +
        (conj (e u) * v u + conj (p u + q u) * deriv e u + conj (e u) * deriv e u) := by
    rw [hdχ u, hχu, (starRingEnd ℂ).map_add (p u + q u) (e u)]
    ring
  have hplane := pair_current z (p u) (q u)
  rw [hnpos, hnneg] at hplane
  change (conj (p u + q u) * v u).im = z * (‖a‖ ^ 2 - ‖b‖ ^ 2) at hplane
  simp only [hprod, Complex.add_im, hplane]

end QG.Scalar.Barriers
