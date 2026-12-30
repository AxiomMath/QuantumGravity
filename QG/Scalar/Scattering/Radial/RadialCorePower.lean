import QG.Scalar.Scattering.Collision.Generators.BoundedInteraction
import QG.Spectral.SparseDisplacement
import Mathlib.Analysis.Calculus.MeanValue

/-! Bounded weights propagate along a Stone group from a quadratic
generator estimate on any graph core. -/

noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel QG.Spectral

private theorem radialCore_exp_bound {f f' : ℝ → ℝ} (K : ℝ)
    (hd : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, |f' t| ≤ K * f t) (s : ℝ) :
    f s ≤ Real.exp (K * |s|) * f 0 := by
  have forward (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t)
      (hb : ∀ t, g' t ≤ K * g t) (r : ℝ) (hr : 0 ≤ r) :
      g r ≤ Real.exp (K * r) * g 0 := by
    let A (t : ℝ) := Real.exp (-(K * t)) * g t
    have ha (t : ℝ) : HasDerivAt A
        (Real.exp (-(K * t)) * (g' t - K * g t)) t := by
      have he := (((hasDerivAt_id t).const_mul K).neg.exp).mul (hg t)
      convert he using 1
      · rfl
      · simp only [id_eq, mul_one, Pi.neg_apply]
        ring
    have hanti : AntitoneOn A (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t _ => (ha t).continuousAt.continuousWithinAt)
        (fun t _ => (ha t).differentiableAt.differentiableWithinAt)
      intro t _
      rw [(ha t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hb t))
    have hineq : Real.exp (-(K * r)) * g r ≤ g 0 := by
      simpa only [A, mul_zero, neg_zero, Real.exp_zero, one_mul] using
        hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _), mul_comm] at hineq
    exact hineq
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact forward f f' hd (fun t => (le_abs_self _).trans (h t)) s hs
  · have hneg (t : ℝ) : HasDerivAt (fun a => f (-a)) (-f' (-t)) t := by
      simpa only [Function.comp_def, mul_neg, mul_one] using (hd (-t)).comp t (hasDerivAt_neg' t)
    have hback := forward (fun t => f (-t)) (fun t => -f' (-t)) hneg
      (fun t => (neg_le_abs _).trans (h (-t))) (-s) (neg_nonneg.mpr hs.le)
    simpa only [neg_neg, neg_zero, abs_of_neg hs] using hback

/-- A relative bound on the real quadratic generator form on a Stone graph
core propagates the seminorm of the bounded weight at both signs of time. -/
theorem radialCore_norm_le {H : Hilbert} (G : BoundedInteraction.Group H)
    {S : Spectrum H} (hS : Stone S G.U) {D : Set H.E} (hD : IsGraphCore S.operator D)
    (W : Op H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v ∈ D, ∀ y, HasDerivAt (fun t => G.U t v) y 0 →
      |(⟪W v,W y⟫_ℂ).re| ≤ C * ‖W v‖^2)
    (s : ℝ) (v : H.E) : ‖W (G.U s v)‖ ≤ Real.exp (C * |s|) * ‖W v‖ := by
  let : InnerProductSpace ℝ H.E := InnerProductSpace.complexToReal
  let K : Set (H.E × H.E) := {q | |(⟪W q.1,W (Complex.I • q.2)⟫_ℂ).re| ≤ C * ‖W q.1‖^2}
  have hK : IsClosed K := by
    apply isClosed_le <;> fun_prop
  have hform {u w : H.E} (hw : Graph S.operator u w) :
      |(⟪W u,W (Complex.I • w)⟫_ℂ).re| ≤ C * ‖W u‖^2 := by
    change (u,w) ∈ K
    refine closure_minimal ?_ hK ((hD _ _).mp hw)
    rintro ⟨u',w'⟩ ⟨hu',hw'⟩
    exact h u' hu' _ ((hS.2 _ _).mpr hw')
  have hdense : Dense (S.operator.domain : Set H.E) := (S.real id measurable_id).dense_domain
  have hclosed : IsClosed {u : H.E | ‖W (G.U s u)‖ ≤ Real.exp (C * |s|) * ‖W u‖} :=
    isClosed_le (W.continuous.comp (G.U s).continuous).norm (continuous_const.mul W.continuous.norm)
  refine closure_minimal ?_ hclosed (hdense v)
  intro u hu
  let w := S.operator ⟨u,hu⟩
  have hw : Graph S.operator u w := ⟨hu,rfl⟩
  let f (t : ℝ) := ‖W (G.U t u)‖^2
  let f' (t : ℝ) := 2 * (⟪W (G.U t u),W (Complex.I • G.U t w)⟫_ℂ).re
  have hf (t : ℝ) : HasDerivAt f (f' t) t := by
    have horbit := (stoneAlong hS hw t).2
    have hweighted := (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t horbit
    exact hweighted.norm_sq
  have hb (t : ℝ) : |f' t| ≤ (2*C) * f t := by
    have ha := hform (stoneAlong hS hw t).1
    unfold f' f
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (by norm_num)
  have hresult := radialCore_exp_bound (2*C) hf hb s
  simp only [f, G.zero] at hresult
  change ‖W (G.U s u)‖ ≤ _
  have hexp := (Real.one_le_exp (mul_nonneg hC (abs_nonneg s))).trans' zero_le_one
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hexp (norm_nonneg _))).mp
  rw [mul_pow, ← Real.exp_nsmul, nsmul_eq_mul]
  simpa only [Nat.cast_ofNat, mul_assoc] using hresult

/-- The generator commutator estimate gives the corresponding weighted
Stone group bound on the full ambient Hilbert space. -/
theorem radialCore_norm_le_of_commutator {H : Hilbert} (G : BoundedInteraction.Group H)
    {S : Spectrum H} (hS : Stone S G.U) {D : Set H.E} (hD : IsGraphCore S.operator D)
    (W : Op H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v ∈ D, ∀ y, HasDerivAt (fun t => G.U t v) y 0 →
      ∃ z, HasDerivAt (fun t => G.U t (W v)) z 0 ∧ ‖W y - z‖ ≤ C * ‖W v‖)
    (s : ℝ) (v : H.E) : ‖W (G.U s v)‖ ≤ Real.exp (C * |s|) * ‖W v‖ := by
  apply radialCore_norm_le G hS hD W hC _ s v
  intro u hu y hy
  obtain ⟨z,hz,herr⟩ := h u hu y hy
  let : InnerProductSpace ℝ H.E := InnerProductSpace.complexToReal
  have hd : HasDerivAt (fun t => ‖G.U t (W u)‖^2)
      (2 * (⟪G.U 0 (W u),z⟫_ℂ).re) 0 := hz.norm_sq
  have hconst : (fun t => ‖G.U t (W u)‖^2) = fun _ => ‖W u‖^2 := by
    funext t
    rw [(G.U t).norm_map]
  rw [hconst, G.zero] at hd
  have hzero : (⟪W u,z⟫_ℂ).re = 0 := by
    have hd' := hd.unique (hasDerivAt_const 0 (‖W u‖^2))
    linarith
  have he : (⟪W u,W y⟫_ℂ).re = (⟪W u,W y-z⟫_ℂ).re := by
    rw [inner_sub_right, Complex.sub_re, hzero, sub_zero]
  rw [he]
  calc
    _ ≤ ‖⟪W u,W y-z⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖W u‖ * ‖W y-z‖ := norm_inner_le_norm _ _
    _ ≤ ‖W u‖ * (C * ‖W u‖) := mul_le_mul_of_nonneg_left herr (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Scattering
