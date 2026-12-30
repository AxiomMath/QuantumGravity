import QG.Scalar.Geometry.Dirichlet.Plancherel
import QG.Scalar.Geometry.Dirichlet.ScalarApprox
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Position fields in the strong Dirichlet space. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal Topology FourierTransform InnerProductSpace ContDiff

namespace QG.Scalar.Geometry

open QG.Geometry QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048

private theorem inverseReal_tendsto_cocompact (g : Space3 → ℂ) :
    Tendsto (inverseReal g) (cocompact Space3) (𝓝 0) := by
  have ha : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hform : inverseReal g =
      fun x => (2 * Real.pi) ^ (-3 / 2 : ℝ) * (𝓕 g (-((2 * Real.pi)⁻¹ • x))).re := by
    funext x
    have h : (∫ k, cis ⟪k, x⟫_ℝ * g k) = 𝓕 g (-((2 * Real.pi)⁻¹ • x)) := by
      rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq']
      exact integral_congr_ae (Eventually.of_forall fun k => by
        change cis ⟪k, x⟫_ℝ * g k =
          Complex.exp (↑(2 * Real.pi * ⟪k, (2 * Real.pi)⁻¹ • x⟫_ℝ) * Complex.I) • g k
        rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        simp [cis, smul_eq_mul, mul_comm Complex.I])
    simp only [inverseReal, h]
  have hscale : Tendsto (fun x : Space3 => -((2 * Real.pi)⁻¹ • x))
      (cocompact Space3) (cocompact Space3) := by
    let e := Homeomorph.smulOfNeZero (α := Space3) (-((2 * Real.pi)⁻¹))
      (neg_ne_zero.mpr (inv_ne_zero ha))
    have he : (fun x : Space3 => -((2 * Real.pi)⁻¹ • x)) = ⇑e := by
      funext x
      change -((2 * Real.pi)⁻¹ • x) = (-((2 * Real.pi)⁻¹)) • x
      rw [neg_smul]
    rw [he]
    exact e.isClosedEmbedding.tendsto_cocompact
  have hFourier : Tendsto (𝓕 g) (cocompact Space3) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact g
  have hr := (Complex.continuous_re.tendsto 0).comp (hFourier.comp hscale)
  rw [hform]
  simpa only [Function.comp_apply, Complex.zero_re, mul_zero] using hr.const_mul ((2 * Real.pi) ^ (-3 / 2 : ℝ))

/-- A decaying physical field with square-integrable first derivatives is in L⁶. -/
theorem memLp_six_of_decay {f : Function3} (hf : ContDiff ℝ 1 f)
    (hd : ∀ i : Axis, MemLp (partialD f i) 2 volume)
    (hdecay : Tendsto f (cocompact Space3) (𝓝 0)) :
    MemLp f 6 volume := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ (s : ℝ) := b s * s
  have hφ : ContDiff ℝ 1 φ := b.contDiff.mul contDiff_id
  have hsφ : HasCompactSupport φ := b.hasCompactSupport.mul_right
  obtain ⟨M, hM⟩ := hφ.continuous_deriv_one.bounded_above_of_compact_support hsφ.deriv
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let r (n : ℕ) : ℝ := n + 1
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hrAt : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  let T (n : ℕ) (t : ℝ) := t - (r n)⁻¹ * φ (r n * t)
  have hT (n : ℕ) : ContDiff ℝ 1 (T n) :=
    contDiff_id.sub (contDiff_const.mul (hφ.comp (contDiff_const.mul contDiff_id)))
  have hT' (n : ℕ) (t : ℝ) : HasDerivAt (T n) (1 - deriv φ (r n * t)) t := by
    have h := (hasDerivAt_id t).sub
      ((((hφ.differentiable one_ne_zero (r n * t)).hasDerivAt).comp t
        (hasDerivAt_const_mul (x := t) (r n))).const_mul (r n)⁻¹)
    have he : (r n)⁻¹ * (deriv φ (r n * t) * r n) = deriv φ (r n * t) := by
      rw [mul_comm (deriv φ (r n * t)), ← mul_assoc, inv_mul_cancel₀ (hr n).ne', one_mul]
    rw [he] at h
    exact h
  let F (n : ℕ) : Function3 := T n ∘ f
  have hF (n : ℕ) : ContDiff ℝ 1 (F n) := (hT n).comp hf
  have hFs (n : ℕ) : HasCompactSupport (F n) := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact]
    have hl : Tendsto (fun x => r n * f x) (cocompact Space3) (𝓝 0) := by
      simpa only [mul_zero] using hdecay.const_mul (r n)
    filter_upwards [Metric.tendsto_nhds.mp hl 1 zero_lt_one] with x hx
    have hb := b.one_of_mem_closedBall (x := r n * f x) hx.le
    change f x - (r n)⁻¹ * (b (r n * f x) * (r n * f x)) = 0
    rw [hb, one_mul, ← mul_assoc, inv_mul_cancel₀ (hr n).ne', one_mul, sub_self]
  have hD (n : ℕ) (i : Axis) :
      lpNorm (partialD (F n) i) 2 volume ≤ (1 + M) * lpNorm (partialD f i) 2 volume := by
    let G : Function3 := fun x => ‖partialD f i x‖
    have hG : MemLp ((1 + M) • G) 2 volume := (hd i).norm.const_smul (1 + M)
    have h := lpNorm_mono_real (f := partialD (F n) i) hG fun x => by
      have hcx := (hT' n (f x)).comp_hasFDerivAt x
        (hf.differentiable one_ne_zero x).hasFDerivAt
      change ‖fderiv ℝ (F n) x (axis i)‖ ≤ (1 + M) * ‖partialD f i x‖
      rw [hcx.fderiv, smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (by simpa only [norm_one] using add_le_add_right (hM (r n * f x)) 1))
        (norm_nonneg _)
    simpa only [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + M),
      G, lpNorm_norm (hd i).aestronglyMeasurable] using h
  let C := compactSobolevConstant * ∑ i : Axis, (1 + M) * lpNorm (partialD f i) 2 volume
  have hb (n : ℕ) : eLpNorm (F n) 6 volume ≤ ENNReal.ofReal C := by
    have hm : MemLp (F n) 6 (volume : Measure Space3) :=
      (hF n).continuous.memLp_of_hasCompactSupport (hFs n)
    rw [← ofReal_lpNorm hm]
    exact ENNReal.ofReal_le_ofReal ((compact_sobolev (hF n) (hFs n)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hD n i) compactSobolevConstant_nonneg))
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      by_cases hx : f x = 0
      · exact Eventually.of_forall fun n => by simp [F, T, φ, hx]
      · filter_upwards [hrAt.eventually_ge_atTop (2 / ‖f x‖)] with n hn
        have hb := b.zero_of_le_dist (x := r n * f x) (by
          change 2 ≤ dist (r n * f x) 0
          rw [dist_zero_right, norm_mul, Real.norm_of_nonneg (hr n).le]
          exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp hn)
        simp [F, T, φ, hb]
  have he : eLpNorm f 6 volume ≤ ENNReal.ofReal C := by
    apply (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hF n).continuous.aestronglyMeasurable)
      f hf.continuous.aestronglyMeasurable hlim).trans
    exact liminf_le_of_frequently_le' (Frequently.of_forall hb)
  exact he.trans_lt ENNReal.ofReal_lt_top

/-- The reconstructed position of smooth energy data is in spatial L⁶. -/
theorem position_memLp_six {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    MemLp (position y i) 6 volume := by
  apply memLp_six_of_decay ((QG.Canonical.Energy.position_smooth hy i).of_le (by norm_num))
  · intro j
    exact (positionDerivative_l2_xNorm_two [j] (by simp) (by simp) hy i).1
  · exact inverseReal_tendsto_cocompact _


namespace Dirichlet

private theorem order_positive (a : Orders 2) (j : Axis) :
    0 < (j :: List.ofFn a.2).length := by simp

private theorem order_le_three (a : Orders 2) (j : Axis) :
    (j :: List.ofFn a.2).length ≤ 3 := by
  simp only [List.length_cons, List.length_ofFn]
  omega

private def positionJetSlot (i : Component) (a : Orders 2) (jk : Axis × Axis) :
    Phase →L[ℝ] PhysicalL2 :=
  if jk.2 = 0 then positionDerivativeLp (jk.1 :: List.ofFn a.2)
    (order_positive a jk.1) (order_le_three a jk.1) i else 0

private def positionJetTensor (i : Component) (a : Orders 2) : Phase →L[ℝ] TensorL2 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (positionJetSlot i a)

private def positionJets (i : Component) : Phase →L[ℝ] Jets 2 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (positionJetTensor i)

/-- Position reconstructed in the strong Dirichlet space from the weighted Fourier coordinates. -/
def positionInput (i : Component) : Phase →L[ℝ] ScalarCompletion 2 :=
  (scalarSpace 2).orthogonalProjectionOnto ∘L positionJets i

private theorem scalarJet_apply (u : ScalarCompletion 2) (a : Orders 2) (j k : Axis) :
    u.val a (j,k) = if k = 0 then scalarDerivativeL2 (j :: List.ofFn a.2)
      (order_positive a j) (order_le_three a j) u else 0 := by
  let E : ScalarCompletion 2 →L[ℝ] PhysicalL2 :=
    PiLp.proj 2 (fun _ : Axis × Axis => PhysicalL2) (𝕜 := ℝ) (j,k) ∘L
      PiLp.proj 2 (fun _ : Orders 2 => TensorL2) (𝕜 := ℝ) a ∘L (scalarSpace 2).subtypeL
  let D : ScalarCompletion 2 →L[ℝ] PhysicalL2 := if k = 0 then scalarDerivativeL2 (j :: List.ofFn a.2)
    (order_positive a j) (order_le_three a j) else 0
  suffices he : E u = D u by
    change E u = _
    rw [he]
    by_cases hk : k = 0 <;> simp [D, hk]
  refine (dense_scalar 2).induction_on u (isClosed_eq E.continuous D.continuous) ?_
  intro f
  change scalarJets 2 f a (j,k) = D (includeScalar 2 f)
  rw [scalarJets_apply]
  change scalarL2 ((if k = 0 then testD j else 0) (testDerivatives (List.ofFn a.2) f)) = _
  by_cases hk : k = 0
  · simp only [D, ite_eq_left hk, scalarDerivativeL2_test]
    rfl
  · simp [D, hk]

private theorem positionJets_eq {y : Amp} (hy : SmoothEnergy y) (i : Component)
    {u : ScalarCompletion 2} (h : ∀ (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3),
      ⇑(scalarDerivativeL2 a h₀ h₃ u) =ᵐ[volume] spatialDerivative (position y i) a) :
    positionJets i (coordinates 2 y) = u.val := by
  apply PiLp.ext
  intro a
  apply PiLp.ext
  rintro ⟨j, k⟩
  change positionJetSlot i a (j,k) (coordinates 2 y) = u.val a (j,k)
  rw [scalarJet_apply]
  by_cases hk : k = 0
  · rw [positionJetSlot, ite_eq_left hk, ite_eq_left hk]
    apply Lp.ext
    exact (positionDerivativeLp_ae _ (order_positive a j) (order_le_three a j) i hy).trans
      (h _ (order_positive a j) (order_le_three a j)).symm
  · simp [positionJetSlot, hk]

private theorem position_smooth_orders {y : Amp} (hy : SmoothEnergy y) (i : Component)
    (m : ℕ) : ContDiff ℝ m (position y i) := by
  have h := position_contDiffOn_of_coordinates (I := Set.univ) (f := fun _ => y)
    (fun _ _ => hy) (fun _ => contDiffOn_const) i
  rw [Set.univ_prod_univ, contDiffOn_univ] at h
  have hp : ContDiff ℝ ∞ (fun x : Space3 => ((0 : ℝ), x)) := contDiff_const.prodMk contDiff_id
  exact (h.comp hp).of_le (by exact_mod_cast le_top)

private theorem positionInput_spec {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    (∀ x, scalarDerivativeBCF [] (by simp) (positionInput i (coordinates 2 y)) x = position y i x) ∧
      ∀ (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3),
        ⇑(scalarDerivativeL2 a h₀ h₃ (positionInput i (coordinates 2 y))) =ᵐ[volume]
          spatialDerivative (position y i) a := by
  obtain ⟨u, hv, hD⟩ := exists_scalar_of_smooth (position y i) (position_smooth_orders hy i)
    (position_memLp_six hy i) (fun a h₀ h₃ => (positionDerivative_l2_xNorm_two a h₀ h₃ hy i).1)
  have he : positionInput i (coordinates 2 y) = u := by
    change (scalarSpace 2).orthogonalProjectionOnto (positionJets i (coordinates 2 y)) = u
    rw [positionJets_eq hy i hD, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [he]
  exact ⟨hv, hD⟩

theorem positionInput_apply {y : Amp} (hy : SmoothEnergy y) (i : Component) (x : Space3) :
    scalarDerivativeBCF [] (by simp) (positionInput i (coordinates 2 y)) x = position y i x :=
  (positionInput_spec hy i).1 x

theorem positionInput_derivative_ae {y : Amp} (hy : SmoothEnergy y) (i : Component)
    (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3) :
    ⇑(scalarDerivativeL2 a h₀ h₃ (positionInput i (coordinates 2 y))) =ᵐ[volume]
      spatialDerivative (position y i) a :=
  (positionInput_spec hy i).2 a h₀ h₃

end Dirichlet

end QG.Scalar.Geometry
