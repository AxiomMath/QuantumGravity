import QG.Geometry.Constraints.Sphere
import QG.Geometry.Constraints.Decay

/-! Approximating a weighted spatial integral by ball integrals,
including mixed derivatives in operator norm. The neighborhood is
chosen before the sphere radius and the differentiation order. -/

noncomputable section
open Filter MeasureTheory Metric
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {g : Function3}

def ballTest (hg : Integrable g) (r : ℝ) : BoundedField →L[ℝ] ℝ :=
  testIntegral (hg.indicator (measurableSet_ball (x := 0) (ε := r)))

theorem ballTest_apply (hg : Integrable g) (r : ℝ) (F : BoundedField) :
    ballTest hg r F = ∫ x in ball 0 r, g x * F x := by
  change (∫ x, (ball 0 r).indicator g x * F x) = _
  rw [← integral_indicator measurableSet_ball]
  simp_rw [Set.indicator_mul_left]

theorem ballTest_tendsto (hg : Integrable g) :
    Tendsto (ballTest hg) atTop (𝓝 (testIntegral hg)) := by
  have ht := tendsto_const_nhds.sub (ball_integral_limit hg.norm)
    (a := ∫ x, ‖g x‖)
  rw [sub_self] at ht
  refine (tendsto_iff_norm_sub_tendsto_zero (f := ballTest hg) (b := testIntegral hg)).mpr ?_
  refine squeeze_zero (fun r => norm_nonneg (ballTest hg r - testIntegral hg)) (fun r => ?_) ht
  change ‖ballTest hg r - testIntegral hg‖ ≤
    (∫ x, ‖g x‖) - ∫ x in ball 0 r, ‖g x‖
  rw [← setIntegral_compl measurableSet_ball hg.norm]
  refine ContinuousLinearMap.opNorm_le_bound (ballTest hg r - testIntegral hg)
    (integral_nonneg fun _ => norm_nonneg _) fun F => ?_
  rw [sub_apply, ballTest_apply, norm_sub_rev]
  change ‖(∫ x, g x * F x) - ∫ x in ball 0 r, g x * F x‖ ≤ _
  rw [← setIntegral_compl measurableSet_ball (integrable_bounded hg F), ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hg.norm.integrableOn.mul_const _)
    (.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm x) (norm_nonneg _))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {d : ℕ}

theorem Decay.pullback {f : H → Function3} (hf : Decay d f)
    {Z : E → H} (ha : AnalyticAt ℝ Z 0) (h0 : Z 0 = 0) : Decay d (f ∘ Z) := by
  obtain ⟨F, hF, he⟩ := hf
  exact ⟨F ∘ Z, hF.comp_of_eq ha h0, (ha.continuousAt.tendsto.mono_right
    (le_of_eq (congrArg nhds h0))).eventually he⟩

/-- Convergence of all orders of the real Fréchet derivatives of
the charges at coordinate spheres, on a common neighborhood. -/
def AnalyticFlux (A : ℝ → E → ℝ) (F : E → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 0, AnalyticAt ℝ F y ∧ (∀ r, 0 < r → AnalyticAt ℝ (A r) y) ∧
    ∀ n : ℕ, Tendsto (fun r => iteratedFDeriv ℝ n (A r) y) atTop
      (𝓝 (iteratedFDeriv ℝ n F y))

theorem AnalyticFlux.congr {A B : ℝ → E → ℝ} {F G : E → ℝ} (hf : AnalyticFlux A F)
    (he : ∀ᶠ y in 𝓝 0, F y = G y ∧ ∀ r, 0 < r → A r y = B r y) :
    AnalyticFlux B G := by
  filter_upwards [hf, he.eventually_nhds] with y hy h
  have hF : F =ᶠ[𝓝 y] G := h.mono fun _ hz => hz.1
  have hA (r : ℝ) (hr : 0 < r) : A r =ᶠ[𝓝 y] B r := h.mono fun _ hz => hz.2 r hr
  refine ⟨hy.1.congr hF, fun r hr => (hy.2.1 r hr).congr (hA r hr), fun n => ?_⟩
  rw [← (hF.iteratedFDeriv ℝ n).eq_of_nhds]
  exact (hy.2.2 n).congr' ((eventually_gt_atTop 0).mono fun r hr =>
    ((hA r hr).iteratedFDeriv ℝ n).eq_of_nhds)

theorem Decay.ball_derivatives {f : E → Function3} (hf : Decay d f) (hd : 12 < d) :
    AnalyticFlux (fun r y => ∫ x in ball 0 r, f y x) (fun y => ∫ x, f y x) := by
  obtain ⟨F, hF, he⟩ := hf
  have hw := weight_integrable hd
  apply AnalyticFlux.congr (A := fun r => ballTest hw r ∘ F) (F := testIntegral hw ∘ F)
  · filter_upwards [hF.eventually_analyticAt] with y hy
    refine ⟨((testIntegral hw).analyticAt _).comp hy, fun r _ =>
      ((ballTest hw r).analyticAt _).comp hy, fun n => ?_⟩
    simp_rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hy.contDiffAt (i := n) le_rfl]
    let D := iteratedFDeriv ℝ n F y
    have ht := ((tendsto_iff_norm_sub_tendsto_zero (f := ballTest hw) (b := testIntegral hw)).mp
      (ballTest_tendsto hw)).mul_const ‖D‖
    rw [zero_mul] at ht
    refine (tendsto_iff_norm_sub_tendsto_zero
      (f := fun r => (ballTest hw r).compContinuousMultilinearMap D)
      (b := (testIntegral hw).compContinuousMultilinearMap D)).mpr
      (squeeze_zero (fun r => norm_nonneg ((ballTest hw r).compContinuousMultilinearMap D -
        (testIntegral hw).compContinuousMultilinearMap D)) (fun r => ?_) ht)
    exact (ballTest hw r - testIntegral hw).norm_compContinuousMultilinearMap_le D
  · filter_upwards [he] with y hy
    rw [funext hy]
    exact ⟨rfl, fun r _ => ballTest_apply hw r _⟩

end QG.Geometry
