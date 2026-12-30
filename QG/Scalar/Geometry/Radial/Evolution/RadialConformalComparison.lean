import QG.Scalar.Geometry.Dirichlet.StationaryConstraints
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The unit end determines the positive conformal factor once the
weighted momentum source agrees. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel QG.Geometry

private theorem glue_hasDerivAt (s : ℝ) :
    HasDerivAt expNegInvGlue (s⁻¹ ^ 2 * expNegInvGlue s) s := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 s

/-- A smooth scalar with unit end and nonnegative weighted Laplacian
above one cannot exceed one. The coefficient is strictly positive. -/
theorem weightedGradient_le_one {u v : Function3} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 1 v) (hvPos : ∀ x, 0 < v x)
    (hEnd : Tendsto u (Bornology.cobounded Space3) (𝓝 1))
    (hSub : ∀ x, 1 < u x →
      0 ≤ divergence (fun i y => v y * partialD u i y) x) :
    ∀ x, u x ≤ 1 := by
  intro x₀
  by_contra! hx₀
  let a := (1 + u x₀) / 2
  have ha : 1 < a := by dsimp [a]; linarith
  have hxa : a < u x₀ := by dsimp [a]; linarith
  let g (x : Space3) := expNegInvGlue (u x - a)
  let J (i : Axis) (x : Space3) := v x * partialD u i x
  let W (i : Axis) (x : Space3) := g x * J i x
  have hg : ContDiff ℝ 1 g :=
    expNegInvGlue.contDiff.comp ((hu.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).sub contDiff_const)
  have hJ (i : Axis) : ContDiff ℝ 1 (J i) := hv.mul (partialD_smooth (m := 1) hu i)
  have hW (i : Axis) : ContDiff ℝ 1 (W i) := hg.mul (hJ i)
  have hOff : ∀ᶠ x in Bornology.cobounded Space3, g x = 0 :=
    (hEnd.eventually (Iio_mem_nhds ha)).mono fun x hx =>
      expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx.le)
  have hSupport : HasCompactSupport g := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    exact hOff
  have hWi (i : Axis) : HasCompactSupport (W i) := hSupport.mul_right
  have hDiff (x : Space3) : HasFDerivAt g
      (((u x-a)⁻¹ ^ 2 * g x) • fderiv ℝ u x) x :=
    by
      have hU := (hu.differentiable (by decide : (2 : ℕ∞ω) ≠ 0) x).hasFDerivAt.sub_const a
      exact (glue_hasDerivAt (u x-a)).comp_hasFDerivAt x hU
  have hDg (i : Axis) (x : Space3) :
      partialD g i x = ((u x-a)⁻¹ ^ 2 * g x) * partialD u i x := by
    rw [partialD, (hDiff x).fderiv]
    rfl
  have hDiv (x : Space3) : divergence W x =
      g x * divergence J x +
        ((u x-a)⁻¹ ^ 2 * g x * v x) * ∑ i, (partialD u i x) ^ 2 := by
    have hOne (i : Axis) : partialD (W i) i x =
        g x * partialD (J i) i x +
          ((u x-a)⁻¹ ^ 2 * g x * v x) * (partialD u i x)^2 := by
      change partialD (fun y => g y * J i y) i x = _
      rw [partialD_mul (hg.differentiable one_ne_zero x) ((hJ i).differentiable one_ne_zero x), hDg]
      dsimp only [J]
      ring
    unfold divergence
    simp only [hOne, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hFirst (x : Space3) : 0 ≤ g x * divergence J x := by
    by_cases hx : a < u x
    · exact mul_nonneg (expNegInvGlue.nonneg _) (hSub x (ha.trans hx))
    · simp [g, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hx))]
  have hSecond (x : Space3) : 0 ≤ (u x-a)⁻¹ ^ 2 * g x * v x := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)) (hvPos x).le
  have hNonneg (x : Space3) : 0 ≤ divergence W x := by
    rw [hDiv]
    exact add_nonneg (hFirst x)
      (mul_nonneg (hSecond x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨hInt, hZero⟩ := compact_current_integral hW hWi
  have hCont : Continuous (divergence W) :=
    continuous_finsetSum _ (fun i _ => partialD_continuous (hW i) i)
  have hZeroAll := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg hNonneg hInt).mp hZero) hCont continuous_zero
  have hGrad (x : Space3) : fderiv ℝ g x = 0 := by
    rw [(hDiff x).fderiv]
    by_cases hx : a < u x
    · have hcoef : 0 < (u x-a)⁻¹ ^ 2 * g x * v x :=
        mul_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hx)))
          (expNegInvGlue.pos_of_pos (sub_pos.mpr hx))) (hvPos x)
      have hz : divergence W x = 0 := congrFun hZeroAll x
      rw [hDiv] at hz
      have hS : ∑ i, (partialD u i x) ^ 2 = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        by_contra! hs
        exact (ne_of_gt (add_pos_of_nonneg_of_pos (hFirst x) (mul_pos hcoef hs))) hz
      have hpart (i : Axis) : partialD u i x = 0 := by
        have h := (Finset.single_le_sum (f := fun j => (partialD u j x)^2)
          (fun j _ => sq_nonneg (partialD u j x)) (Finset.mem_univ i)).trans_eq hS
        nlinarith
      rw [fderiv_partialD]
      simp [hpart]
    · simp [g, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hx))]
  obtain ⟨x, hx⟩ := hOff.exists
  have he : g = (fun _ => (0 : ℝ)) :=
    eq_of_fderiv_eq (hg.differentiable one_ne_zero) (differentiable_const 0)
      (by simp [hGrad]) x hx
  exact (expNegInvGlue.pos_of_pos (sub_pos.mpr hxa)).ne' (congrFun he x₀)

private theorem conformal_quotient_flux {u v : Function3}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hvPos : ∀ x, 0 < v x) (x : Space3) :
    divergence (fun i y => v y ^ 2 * partialD (u / v) i y) x =
      v x * grad2 u x - u x * grad2 v x := by
  let w := u / v
  have hw : ContDiff ℝ 2 w := hu.div hv fun y => (hvPos y).ne'
  have hU (y : Space3) : w y * v y = u y := div_mul_cancel₀ _ (hvPos y).ne'
  have hFlux (i : Axis) : (fun y => v y ^ 2 * partialD w i y) =
      fun y => v y * partialD u i y - u y * partialD v i y := by
    funext y
    have h := partialD_mul (hw.differentiable (by decide) y) (hv.differentiable (by decide) y) i
    rw [show (fun z => w z * v z) = u from funext hU] at h
    rw [h, ← hU y]
    ring
  change divergence (fun i y => v y ^ 2 * partialD w i y) x = _
  simp_rw [divergence, hFlux]
  have hTerm (i : Axis) :
      partialD (fun y => v y * partialD u i y - u y * partialD v i y) i x =
        v x * partialD (partialD u i) i x - u x * partialD (partialD v i) i x := by
    have hp : DifferentiableAt ℝ (fun y => v y * partialD u i y) x :=
      (hv.differentiable (by decide) x).mul ((partialD_smooth (m := 1) hu i).differentiable one_ne_zero x)
    have hq : DifferentiableAt ℝ (fun y => u y * partialD v i y) x :=
      (hu.differentiable (by decide) x).mul ((partialD_smooth (m := 1) hv i).differentiable one_ne_zero x)
    have hd : partialD (fun y => v y * partialD u i y - u y * partialD v i y) i x =
        partialD (fun y => v y * partialD u i y) i x -
          partialD (fun y => u y * partialD v i y) i x := by
      change fderiv ℝ ((fun y => v y * partialD u i y) -
        (fun y => u y * partialD v i y)) x (axis i) = _
      rw [fderiv_sub hp hq, sub_apply]
      rfl
    rw [hd, partialD_mul (hv.differentiable (by decide) x)
      ((partialD_smooth (m := 1) hu i).differentiable one_ne_zero x),
      partialD_mul (hu.differentiable (by decide) x)
      ((partialD_smooth (m := 1) hv i).differentiable one_ne_zero x)]
    ring
  simp only [hTerm, grad2, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The positive conformal equation with a fixed linear potential and a
common nonnegative inverse-power source has at most one smooth unit end. -/
theorem conformal_factor_unique {u v F G : Function3}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huPos : ∀ x, 0 < u x) (hvPos : ∀ x, 0 < v x)
    (huEnd : Tendsto u (Bornology.cobounded Space3) (𝓝 1))
    (hvEnd : Tendsto v (Bornology.cobounded Space3) (𝓝 1))
    (hG : ∀ x, 0 ≤ G x)
    (huE : ∀ x, -grad2 u x = F x * u x + G x * u x ^ (-7 : ℤ))
    (hvE : ∀ x, -grad2 v x = F x * v x + G x * v x ^ (-7 : ℤ)) : u = v := by
  have compare {p q : Function3} (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
      (hpPos : ∀ x, 0 < p x) (hqPos : ∀ x, 0 < q x)
      (hpEnd : Tendsto p (Bornology.cobounded Space3) (𝓝 1))
      (hqEnd : Tendsto q (Bornology.cobounded Space3) (𝓝 1))
      (hpE : ∀ x, -grad2 p x = F x * p x + G x * p x ^ (-7 : ℤ))
      (hqE : ∀ x, -grad2 q x = F x * q x + G x * q x ^ (-7 : ℤ)) (x : Space3) :
      p x ≤ q x := by
    have hEnd : Tendsto (p / q) (Bornology.cobounded Space3) (𝓝 1) := by
      simpa only [div_self one_ne_zero] using hpEnd.div hqEnd one_ne_zero
    have hs := weightedGradient_le_one (hp.div hq (fun y => (hqPos y).ne'))
      ((hq.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).pow 2)
      (fun y => sq_pos_of_pos (hqPos y)) hEnd ?_ x
    · exact (div_le_iff₀ (hqPos x)).mp hs |>.trans_eq (one_mul _)
    · intro y hy
      change 1 < p y / q y at hy
      have hy' : q y < p y := by simpa only [one_mul] using (lt_div_iff₀ (hqPos y)).mp hy
      rw [conformal_quotient_flux hp hq hqPos]
      have hEq : q y * grad2 p y - p y * grad2 q y =
          G y * (p y * q y ^ (-7 : ℤ) - q y * p y ^ (-7 : ℤ)) := by
        linear_combination -q y * hpE y + p y * hqE y
      rw [hEq]
      apply mul_nonneg (hG y) (sub_nonneg.mpr ?_)
      have hInv : (p y) ^ (-7 : ℤ) ≤ (q y) ^ (-7 : ℤ) := by
        rw [show (-7 : ℤ) = -(7 : ℤ) by rfl, zpow_neg, zpow_neg]
        exact (inv_le_inv₀ (pow_pos (hpPos y) _) (pow_pos (hqPos y) _)).2
          (pow_le_pow_left₀ (hqPos y).le hy'.le _)
      exact mul_le_mul hy'.le hInv (zpow_nonneg (hpPos y).le _) (hpPos y).le
  exact funext fun x => le_antisymm
    (compare hu hv huPos hvPos huEnd hvEnd huE hvE x)
    (compare hv hu hvPos huPos hvEnd huEnd hvE huE x)

end QG.Scalar.Geometry
