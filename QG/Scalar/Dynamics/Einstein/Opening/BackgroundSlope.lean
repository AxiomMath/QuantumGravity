import QG.Scalar.Fields.Returns.Laws.ScaledHistory

/-! The quadratic error of the background slope on a normalized opening ray. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry (x_smul xNorm_smul xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X pair_sub_left)
open private gradient_origin from QG.Scalar.Fields.Returns.Laws.ScaledHistory

set_option autoImplicit false

/-- The paired gradient differs from its vacuum slope by a quadratic
error throughout the normalized opening ray. -/
theorem opening_background_slope {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {u : Amp} (hu : X 2 u) (hUnit : normAmp u = 1) {b : ℝ} (hb : 0 < b)
    (hBall : inBall e.radius (b • u)) {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    |2 * (pairAmp (e.grad (t • u)) u).re - 2*t| ≤ 2 * e.bound * xNorm 2 u * b^2 := by
  have huA := (amplitude_norm_of_X hu).1
  have hBound : 0 ≤ e.bound := zero_le_one.trans e.positive.2.2.2.1
  have hRayBall (s : ℝ) (hs : s ∈ Icc 0 b) : inBall e.radius (s • u) := by
    have hEndpoint := hBall.2
    rw [xNorm_smul b hu, abs_of_pos hb] at hEndpoint
    refine ⟨x_smul s hu, ?_⟩
    rw [xNorm_smul s hu, abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (xNorm_nonneg 2 u)).trans_lt hEndpoint
  let g (s : ℝ) := (pairAmp (e.grad (s • u)) u).re
  let F (s : ℝ) := g s - s
  let C := e.bound * xNorm 2 u * b
  have hSelf : (pairAmp u u).re = 1 := by
    rw [pair_norm_sq huA, hUnit]
    norm_num
  have hSlope (s : ℝ) (hs : s ∈ Icc 0 b) : ∃ d, HasDerivAt F d s ∧ ‖d‖ ≤ C := by
    have hsBall := hRayBall s hs
    have hg0 := (amplitude_norm_of_X (e.analytic (s • u) hsBall).1).1
    obtain ⟨v, hv, hErr⟩ := (e.slope (s • u) hsBall u hu).2
    let q (a : ℝ) := a⁻¹ • (e.grad (s • u + a • u) - e.grad (s • u))
    change L2Limit (𝓝[≠] 0) q v at hv
    have hPair : Tendsto (fun a => (pairAmp (q a) u).re) (𝓝[≠] 0) (𝓝 (pairAmp v u).re) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv.2.2
      filter_upwards [hv.2.1] with a ha
      rw [Real.norm_eq_abs, ← Complex.sub_re, ← pair_sub_left ha hv.1 huA]
      exact (Complex.abs_re_le_norm _).trans (by
        simpa only [hUnit, mul_one] using pair_bound (amplitude_sub ha hv.1) huA)
    have hNear : ∀ᶠ a : ℝ in 𝓝[≠] 0, inBall e.radius ((s+a) • u) := by
      have hCont : Continuous (fun a : ℝ => |s+a| * xNorm 2 u) :=
        ((continuous_const.add continuous_id).abs.mul continuous_const)
      have hNear₀ := (hCont.continuousAt (x := (0 : ℝ))).eventually_lt_const
        (show |s+0| * xNorm 2 u < e.radius by simpa only [add_zero, xNorm_smul s hu] using hsBall.2)
      filter_upwards [hNear₀.filter_mono nhdsWithin_le_nhds] with a ha
      exact ⟨x_smul (s+a) hu, by simpa only [xNorm_smul (s+a) hu] using ha⟩
    have hg : HasDerivAt g (pairAmp v u).re s := by
      apply hasDerivAt_iff_tendsto_slope_zero.mpr
      refine hPair.congr' ?_
      filter_upwards [hNear] with a ha
      have hg₁ := (amplitude_norm_of_X (e.analytic ((s+a) • u) ha).1).1
      change (pairAmp (((a⁻¹ : ℝ) : ℂ) • (e.grad (s • u + a • u) - e.grad (s • u))) u).re =
        a⁻¹ * ((pairAmp (e.grad ((s+a) • u)) u).re - (pairAmp (e.grad (s • u)) u).re)
      rw [← add_smul, pair_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
        pair_sub_left hg₁ hg0 huA, Complex.sub_re]
    refine ⟨(pairAmp v u).re - 1, hg.sub (hasDerivAt_id' s), ?_⟩
    rw [Real.norm_eq_abs, ← hSelf, ← Complex.sub_re, ← pair_sub_left hv.1 huA huA]
    refine (Complex.abs_re_le_norm _).trans ((pair_bound (amplitude_sub hv.1 huA) huA).trans ?_)
    rw [hUnit, mul_one] at hErr ⊢
    rw [xNorm_smul s hu, abs_of_nonneg hs.1] at hErr
    calc
      _ ≤ e.bound * (s * xNorm 2 u) := hErr
      _ ≤ e.bound * (b * xNorm 2 u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 (xNorm_nonneg 2 u)) hBound
      _ = C := by unfold C; ring
  have hMean := Convex.norm_image_sub_le_of_norm_deriv_le (f := F)
    (fun s hs => (hSlope s hs).choose_spec.1.differentiableAt)
    (fun s hs => by
      obtain ⟨d, hd, hD⟩ := hSlope s hs
      rw [hd.deriv]
      exact hD)
    (convex_Icc (0 : ℝ) b) ⟨le_rfl, hb.le⟩ ht
  have hF₀ : F 0 = 0 := by
    dsimp only [F, g]
    rw [zero_smul, realFrame_pair_congr (gradient_origin e) EventuallyEq.rfl,
      ← ampLp_inner zero_amplitude huA, ampLp_zero, inner_zero_left, Complex.zero_re, sub_zero]
  have hFt : |F t| ≤ C * t := by
    simpa only [hF₀, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] using hMean
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hBound (xNorm_nonneg 2 u)) hb.le
  calc
    _ = 2 * |F t| := by
      rw [show 2 * (pairAmp (e.grad (t • u)) u).re - 2*t = 2 * F t by dsimp only [F, g]; ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * (C * b) := mul_le_mul_of_nonneg_left
      (hFt.trans (mul_le_mul_of_nonneg_left ht.2 hC)) (by norm_num)
    _ = _ := by unfold C; ring

end QG.Scalar.Dynamics.Einstein
