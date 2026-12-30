import QG.Scalar.Geometry.Dirichlet.ResidualLinear
import QG.Scalar.Fields.Reconstruction.SourcedGraph
import QG.Scalar.Fields.Reconstruction.SourcedMargins
import QG.Scalar.Fields.Reconstruction.SourcedFirstVariation
import QG.Scalar.Fields.Reconstruction.StrongMetricSourceResidual
import QG.Scalar.Fields.Reconstruction.AuxiliaryAction

/-! The actual weak sourced equation and the canonical stationary tests. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical Canonical.BH.RegularFlow
open QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000

/-- Forgetting the source and reordering the full action coordinates are
continuous linear operations on the completed chart. -/
private def sourcedBase : SourcedFieldInput →L[ℝ] FieldInput :=
  (ContinuousLinearMap.fst ℝ Phase MetricSourceCoordinates ∘L
    ContinuousLinearMap.fst ℝ (Phase × MetricSourceCoordinates) (Auxiliary 2)).prod
    (ContinuousLinearMap.snd ℝ (Phase × MetricSourceCoordinates) (Auxiliary 2))

private def sourcedReorder : SourcedFieldInput →L[ℝ] StrongMetricInput :=
  sourcedBase.prod (ContinuousLinearMap.snd ℝ Phase MetricSourceCoordinates ∘L
    ContinuousLinearMap.fst ℝ (Phase × MetricSourceCoordinates) (Auxiliary 2))

private theorem fderiv_precompose_at_zero
    {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : V →L[ℝ] W) {f : W → Z} (hf : DifferentiableAt ℝ f 0) :
    HasFDerivAt (fun v => f (L v)) ((fderiv ℝ f 0).comp L) 0 := by
  have hg : HasFDerivAt f (fderiv ℝ f 0) (L 0) := by simpa only [map_zero] using hf.hasFDerivAt
  exact hg.comp 0 L.hasFDerivAt

/-- The sum of the physical zero-source load and the scalar source load
has the same vacuum auxiliary derivative as the original zero-source load. -/
theorem physicalSourcedResidual (c : Constants) :
    ∃ F : SourcedFieldInput → Load, AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧
      (∀ z : Phase × MetricSourceCoordinates, ∀ a b : TestAux,
        fderiv ℝ F 0 (z, includeAux 2 a) (includeAux 2 b) =
          ∑ i : Orders 2, hilbertForm c (differentiate (List.ofFn i.2) a)
            (differentiate (List.ofFn i.2) b)) ∧
      ∃ R > 0, RepresentsSourcedResidual c F R := by
  obtain ⟨F₀,hF₀,hz₀,hD₀,r₀,hr₀,hrep₀⟩ := representedResidual c
  obtain ⟨S,hS,hzS,hDS,r₁,hr₁,_,hrep₁⟩ := representedMetricSourceResidual c
  let F : SourcedFieldInput → Load := fun z => F₀ (sourcedBase z) + S (sourcedReorder z)
  have hL₀ : AnalyticAt ℝ (sourcedBase : SourcedFieldInput → FieldInput) 0 :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := SourcedFieldInput) (F := FieldInput) sourcedBase 0
  have hL₁ : AnalyticAt ℝ (sourcedReorder : SourcedFieldInput → StrongMetricInput) 0 :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := SourcedFieldInput) (F := StrongMetricInput)
      sourcedReorder 0
  have hFa : AnalyticAt ℝ F 0 := (hF₀.comp_of_eq hL₀ (map_zero _)).fun_add
    (hS.comp_of_eq hL₁ (map_zero _))
  have d₀ := fderiv_precompose_at_zero sourcedBase hF₀.differentiableAt
  have d₁ := fderiv_precompose_at_zero sourcedReorder hS.differentiableAt
  have hdiff : HasFDerivAt F ((fderiv ℝ F₀ 0).comp sourcedBase +
      (fderiv ℝ S 0).comp sourcedReorder) 0 := d₀.add d₁
  refine ⟨F,hFa,by simp [F,hz₀,hzS],?_,min r₀ r₁,lt_min hr₀ hr₁,?_⟩
  · intro z a b
    rw [hdiff.fderiv, hDS]
    simp only [ContinuousLinearMap.zero_comp, add_zero, ContinuousLinearMap.comp_apply]
    change fderiv ℝ F₀ 0 (z.1, includeAux 2 a) (includeAux 2 b) = _
    exact residualLinearization c F₀ hD₀ z.1 a b
  · intro y s p hy hs b
    have h₀ : xNorm 2 y + ‖p‖ < r₀ := by linarith only [hs.trans_le (min_le_left _ _), norm_nonneg s]
    have h₁ : xNorm 2 y + ‖p‖ + ‖s‖ < r₁ := by linarith only [hs.trans_le (min_le_right _ _)]
    change F₀ (coordinates 2 y, p) (includeAux 2 b) +
      S ((coordinates 2 y, p), s) (includeAux 2 b) = _
    exact congrArg₂ (· + ·) (hrep₀ y p hy h₀ b) (hrep₁ y p s hy h₁ b).2

theorem physicalSourcedGraph {c : Constants} (B : StationaryEnergy c) :
    ∃ (F : SourcedFieldInput → Load) (R : ℝ), RepresentsSourcedResidual c F R ∧
      Nonempty (SourcedGraph B F R) := by
  obtain ⟨F,hF,hz,hD,R,hR,hrep⟩ := physicalSourcedResidual c
  exact ⟨F,R,hrep,sourcedGraph_of_represented B F hF hz hD hR hrep⟩

/-- The analytic sourced action and all its physical Lebesgue summands
are defined on a common strong ball. -/
structure PhysicalSourcedAction (c : Constants) where
  A : StrongMetricInput → ℝ
  radius : ℝ
  positive : 0 < radius
  analytic : AnalyticOnNhd ℝ A (Metric.ball 0 radius)
  finite : ∀ y s p, SmoothEnergy y → xNorm 2 y + ‖s‖ + ‖p‖ < radius →
    Energy.finite c y (metricSourceValue s) (realizeAux p)
  exactAction : ∀ y s p, SmoothEnergy y → xNorm 2 y + ‖s‖ + ‖p‖ < radius →
    (∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f) →
    A ((coordinates 2 y,p),s) = Energy.action c y (metricSourceValue s) (realizeAux p)

theorem physicalSourcedAction (c : Constants) : Nonempty (PhysicalSourcedAction c) := by
  obtain ⟨A,_,_,r,hr,hA,hEq⟩ := strongMetricAction c
  obtain ⟨_,_,_,d,hd,_,hsource⟩ := strongMetricCorrection c
  obtain ⟨e,he,hbase⟩ := realizeAux_finite c
  let R := min r (min d e)
  have hRr : R ≤ r := min_le_left _ _
  have hRd : R ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hRe : R ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨A,R,lt_min hr (lt_min hd he),hA.mono (Metric.ball_subset_ball hRr),?_,?_⟩⟩
  · intro y s p hy hs
    have h₀ : xNorm 2 y + ‖p‖ < e := by linarith only [hs.trans_le hRe, norm_nonneg s]
    have h₁ : xNorm 2 y + ‖p‖ + ‖s‖ < d := by linarith only [hs.trans_le hRd]
    obtain ⟨hb,hl,hsh,_⟩ := hbase y p hy h₀
    exact ⟨hb,hl,hsh,(hsource y p s hy h₁).1⟩
  · intro y s p hy hs hp
    exact hEq y p s hy (by linarith only [hs.trans_le hRr]) hp

theorem strongMetricInput_mem_ball {y : Amp} (hy : SmoothEnergy y)
    {s : MetricSourceCoordinates} {p : Auxiliary 2} {R : ℝ}
    (hs : xNorm 2 y + ‖s‖ + ‖p‖ < R) :
    (((coordinates 2 y,p),s) : StrongMetricInput) ∈ Metric.ball 0 R := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
  have h₀ := coordinates_norm_le_xNorm (hy 2)
  have h₁ := xNorm_nonneg 2 y
  exact max_lt (max_lt (by linarith only [h₀,hs,norm_nonneg s,norm_nonneg p])
    (by linarith only [h₁,hs,norm_nonneg s])) (by linarith only [h₁,hs,norm_nonneg p])

private theorem PhysicalSourcedAction.planes {c : Constants} (A : PhysicalSourcedAction c)
    {y : Amp} {s : MetricSourceCoordinates} {p : Auxiliary 2}
    (hy : SmoothEnergy y) (hs : xNorm 2 y + ‖s‖ + ‖p‖ < A.radius)
    (hp : ∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f)
    {v w : Aux} (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    let plane := fun t : ℝ × ℝ => realizeAux p + t.1 • v + t.2 • w
    (∀ᶠ t in 𝓝 0, Energy.finite c y (metricSourceValue s) (plane t)) ∧
      ContDiffAt ℝ 2 (Energy.action c y (metricSourceValue s) ∘ plane) 0 := by
  obtain ⟨v,rfl⟩ := exists_testAux hv
  obtain ⟨w,rfl⟩ := exists_testAux hw
  let P (t : ℝ × ℝ) := p + t.1 • includeAux 2 v + t.2 • includeAux 2 w
  have hP : ContDiff ℝ 2 P :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
  have hP₀ : P 0 = p := by simp [P]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ × ℝ), xNorm 2 y + ‖s‖ + ‖P t‖ < A.radius :=
    (hP.continuous.continuousAt.norm.const_add _).eventually
      (gt_mem_nhds (by simpa only [hP₀] using hs))
  have hplane (t : ℝ × ℝ) : realizeAux (P t) =
      realizeAux p + t.1 • testAux v + t.2 • testAux w := by
    simp only [P, realizeAux_line, realizeAux_test]
  refine ⟨hnear.mono (fun t ht => by simpa only [hplane] using A.finite y s _ hy ht),?_⟩
  have harg : ContDiff ℝ 2 (fun t => (((coordinates 2 y,P t),s) : StrongMetricInput)) :=
    (contDiff_const.prodMk hP).prodMk contDiff_const
  have hAnalytic : AnalyticAt ℝ A.A (((coordinates 2 y,P 0),s) : StrongMetricInput) := by
    rw [hP₀]
    exact A.analytic _ (strongMetricInput_mem_ball hy hs)
  have hlocal := (hAnalytic.contDiffAt (n := 2)).comp 0 harg.contDiffAt
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hnear] with t ht
  have hsm : ∀ f ∈ auxFields (realizeAux (P t)), ∀ n : ℕ, ContDiff ℝ n f := by
    rw [hplane]
    exact auxFields_line_smooth (auxFields_line_smooth hp hv t.1) hw t.2
  simpa only [Function.comp_apply,hplane] using (A.exactAction y s (P t) hy ht hsm).symm

/-- An exact root on the small strong chart is stationary for the original
Lebesgue action on every compact auxiliary line and test plane. -/
theorem stationary_of_sourced_root {c : Constants} (A : PhysicalSourcedAction c)
    {F : SourcedFieldInput → Load} {R : ℝ} (hF : RepresentsSourcedResidual c F R)
    {y : Amp} {s : MetricSourceCoordinates} {p : Auxiliary 2} (hy : SmoothEnergy y)
    (hA : xNorm 2 y + ‖s‖ + ‖p‖ < A.radius) (hR : xNorm 2 y + ‖s‖ + ‖p‖ < R)
    (hp : ∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f)
    (hreg : Energy.RegularPoint c y (realizeAux p))
    (hmargins : ∀ r, (spatialBlock (liftMetric c y (realizeAux p) r + metricSourceValue s r)).PosDef ∧
      (liftMetric c y (realizeAux p) r + metricSourceValue s r).det < 0)
    (hc : Continuous (metricSourceValue s)) (hK : HasCompactSupport (metricSourceValue s))
    (hroot : F ((coordinates 2 y,s),p) = 0) :
    Energy.Stationary c y (metricSourceValue s) (realizeAux p) := by
  have hf := A.finite y s p hy hA
  have hf₀ : Energy.finite c y 0 (realizeAux p) :=
    ⟨hf.1,hf.2.1,hf.2.2.1,by
      rw [show Energy.source c y 0 (realizeAux p) = 0 from funext
        (fun r => Energy.source_off c y 0 (realizeAux p) r rfl)]
      exact integrable_zero _ _ _⟩
  refine ⟨realizeAux_stationary_regular hp, realizeAux_stationary_dirichlet p,
    fun r => ⟨hreg.positive r,hreg.lapse r,hmargins r⟩,hf,?_,
    fun _ _ hv hw => A.planes hy hA hp hv hw⟩
  intro v hv
  have h₀ := zeroSource_action_hasDerivAt_weakVariation hreg hy hp hf₀ hv
  have h₁ := energySource_integral_hasDerivAt hy hreg hc hK hv
    (fun r _ => ⟨(hmargins r).1.det_pos,(hmargins r).2⟩)
  have hz : weakVariation c y (realizeAux p) v +
      metricSourceVariation c y (metricSourceValue s) (realizeAux p) v = 0 := by
    obtain ⟨b,rfl⟩ := exists_testAux hv
    obtain ⟨d,rfl⟩ := ellipticAux_surjective b
    rw [← hF y s p hy hR d, hroot, _root_.zero_apply]
  have he (t : ℝ) :
      Energy.action c y (metricSourceValue s) (realizeAux p + t • v) =
        Energy.action c y 0 (realizeAux p + t • v) +
          ∫ r, Energy.source c y (metricSourceValue s) (realizeAux p + t • v) r := by
    simp [Energy.action,Energy.source]
  rw [show (fun t : ℝ => Energy.action c y (metricSourceValue s) (realizeAux p + t • v)) =
      _ from funext he]
  simpa only [hz, Pi.add_apply] using! h₀.add h₁

end QG.Scalar.Fields
