import QG.Scalar.Measurements.Area.Traces.PairRead
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Uniqueness of a continuous ray readout from compact scalar tests,
and from compact zero-integral tensor tests with the affine vertex jet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null

variable {f g : ℝ → ℝ}

theorem Test.integrable_mul (hg : Test g) (hf : ContinuousOn f (Ioi 0)) :
    Integrable (fun t => f t * g t) := by
  refine (integrableOn_iff_integrable_of_support_subset
    ((subset_tsupport _).trans tsupport_mul_subset_right)).mp ?_
  exact ((hf.mono hg.positive).mul hg.smooth.continuous.continuousOn).integrableOn_compact
    hg.compact

theorem Test.integrable (hg : Test g) : Integrable g :=
  hg.smooth.continuous.integrable_of_hasCompactSupport hg.compact

theorem Test.primitive (hg : Test g) (hz : (∫ t, g t) = 0) :
    ∃ p, Test p ∧ deriv p = g := by
  obtain ⟨J,_,hJ⟩ := hg.band ⟨2,1,by norm_num⟩
  have ha : 0 < J.A := sub_pos.mpr J.inside.2
  have hb : 0 < J.B := by unfold Band.B; linarith [J.inside.1,J.inside.2]
  let p := fun x => ∫ t in (0 : ℝ)..x, g t
  have h (x : ℝ) : HasDerivAt p (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.integrable.intervalIntegrable)
      hg.smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg.smooth.continuous.continuousAt
  have he : deriv p = g := funext fun x => (h x).deriv
  have hs : tsupport p ⊆ Icc J.A J.B := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hn
    apply hx
    rcases not_and_or.mp hn with hL|hR
    · have hlt : x < J.A := lt_of_not_ge hL
      unfold p
      apply intervalIntegral.integral_zero_ae
      refine Eventually.of_forall fun t ht => ?_
      exact image_eq_zero_of_notMem_tsupport fun h => (hJ h).1.not_ge
        (ht.2.trans (max_le ha.le hlt.le))
    · have hlt : J.B < x := lt_of_not_ge hR
      rw [show p x = _ from intervalIntegral.integral_of_le (f := g) (hb.trans hlt).le]
      conv_rhs => rw [← hz]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      exact image_eq_zero_of_notMem_tsupport fun h =>
        ht ⟨ha.trans (hJ h).1,(hJ h).2.le.trans hlt.le⟩
  exact ⟨p,⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (h x).differentiableAt,he.symm ▸ hg.smooth⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,fun _ ht => ha.trans_le (hs ht).1⟩,he⟩

private theorem unit_test : ∃ b, Test b ∧ (∫ t, b t) = 1 := by
  let β : ContDiffBump (2 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨β.normed volume,⟨β.contDiff_normed,β.hasCompactSupport_normed,?_⟩,β.integral_normed⟩
  rw [β.tsupport_normed_eq]
  intro t ht
  rw [Metric.mem_closedBall,Real.dist_eq] at ht
  change |t-2| ≤ 1 at ht
  exact show 0 < t by linarith [(abs_le.mp ht).1]

private theorem centered {b : ℝ → ℝ} (hg : Test g) (hb : Test b) (h₁ : (∫ t,b t) = 1) :
    let q := fun t => g t - (∫ r,g r) * b t
    Test q ∧ (∫ t,q t) = 0 := by
  intro q
  have hd : ContDiff ℝ ∞ q := hg.smooth.sub (contDiff_const.mul hb.smooth)
  have hc : HasCompactSupport q := hg.compact.sub (hb.compact.mul_left (f := fun _ => ∫ r,g r))
  refine ⟨⟨hd,hc,(tsupport_sub _ _).trans (union_subset hg.positive
    (tsupport_mul_subset_right.trans hb.positive))⟩,?_⟩
  unfold q
  rw [integral_sub hg.integrable (hb.integrable.const_mul _),integral_const_mul,h₁,mul_one,sub_self]

theorem weak_constant (hf : ContinuousOn f (Ioi 0))
    (h : ∀ g, Test g → (∫ t,f t * deriv g t) = 0) :
    ∃ C, ∀ t > (0 : ℝ), f t = C := by
  obtain ⟨b,hb,h₁⟩ := unit_test
  let C := ∫ t,f t * b t
  have hD : ContinuousOn (fun x => f x - C) (Ioi 0) := hf.sub continuousOn_const
  have hae : ∀ᵐ t ∂volume, t ∈ Ioi (0:ℝ) → f t - C = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hD.locallyIntegrableOn measurableSet_Ioi)
    intro g hd hc hs
    have hg : Test g := ⟨hd,hc,hs⟩
    obtain ⟨hQ,hZ⟩ := centered hg hb h₁
    obtain ⟨p,hp,he⟩ := hQ.primitive hZ
    have h0 := h p hp
    rw [he] at h0
    have hid (t : ℝ) : f t * (g t - (∫ r,g r) * b t) =
        f t * g t - (∫ r,g r) * (f t * b t) := by ring
    simp_rw [hid] at h0
    rw [integral_sub (hg.integrable_mul hf) ((hb.integrable_mul hf).const_mul _),
      integral_const_mul] at h0
    simp_rw [smul_eq_mul,mul_sub,mul_comm (g _) (f _)]
    rw [integral_sub (hg.integrable_mul hf) (hg.integrable.mul_const _),integral_mul_const]
    exact h0
  have hEq : EqOn (fun t => f t - C) (fun _ => (0 : ℝ)) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioi).2 hae)
      isOpen_Ioi hD continuousOn_const
  exact ⟨C,fun t ht => sub_eq_zero.mp (hEq ht)⟩

theorem weak_affine (hf : ContinuousOn f (Ioi 0))
    (h : ∀ g, Test g → (∫ t,g t) = 0 → (∫ t,f t * deriv g t) = 0) :
    ∃ A B, ∀ t > (0 : ℝ), f t = A + B*t := by
  obtain ⟨b,hb,h₁⟩ := unit_test
  let C := ∫ t,f t * deriv b t
  have hlin : ContinuousOn (fun x : ℝ => C*x) (Ioi 0) := continuousOn_const.mul continuousOn_id
  obtain ⟨A,hA⟩ := weak_constant (hf.add hlin) (by
    intro g hg
    obtain ⟨hQ,hZ⟩ := centered hg hb h₁
    have h0 := h _ hQ hZ
    have hd (t : ℝ) : deriv (fun x => g x - (∫ r,g r) * b x) t =
        deriv g t - (∫ r,g r) * deriv b t :=
      (((hg.smooth.differentiable (by simp)) t).hasDerivAt.sub
        (((hb.smooth.differentiable (by simp)) t).hasDerivAt.const_mul _)).deriv
    have hid (t : ℝ) : f t * (deriv g t - (∫ r,g r) * deriv b t) =
        f t * deriv g t - (∫ r,g r) * (f t * deriv b t) := by ring
    simp_rw [hd,hid] at h0
    rw [integral_sub (hg.derivative.integrable_mul hf)
      ((hb.derivative.integrable_mul hf).const_mul _),integral_const_mul] at h0
    have he (x : ℝ) : HasDerivAt (fun t : ℝ => C*t) C x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul C
    have hi := integral_mul_deriv_eq_deriv_mul_of_integrable (u' := fun _ => C)
      (fun t _ => he t) (fun t _ => (hg.smooth.differentiable (by simp) t).hasDerivAt)
      (hg.derivative.integrable_mul hlin) (hg.integrable.const_mul C) (hg.integrable_mul hlin)
    rw [integral_const_mul] at hi
    simp only [Pi.add_apply,add_mul]
    rw [integral_add (hg.derivative.integrable_mul hf) (hg.derivative.integrable_mul hlin),
      hi,← sub_eq_add_neg,mul_comm C]
    exact h0)
  refine ⟨A,-C,fun t ht => ?_⟩
  have hAt : f t + C*t = A := hA t ht
  linarith only [hAt]

end QG.Scalar.Measurements.Area.Sky
