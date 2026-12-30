import QG.Scalar.Geometry.Spacetime.BoundaryVerticalAccess

/-! Strictly future timelike pieces stay causal under independent
perturbations of both endpoints. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment

set_option maxHeartbeats 950000 in
/-- A smooth timelike path with strictly increasing coordinate time can be
perturbed at its endpoints, while keeping its entire trace in the open strip. -/
theorem eventually_causalPiece_of_strict_path {c : Constants} {A : Wait}
    (hS : SolvedWait c A) {f : ℝ → Four} (hf : ContDiff ℝ 1 f)
    (hCone : ∀ t ∈ Icc (0 : ℝ) 1, (f t).1 ∈ A.times ∧ 0 < (deriv f t).1 ∧
      metricPair (A.metric (f t)) (deriv f t) (deriv f t) < 0) :
    ∀ᶠ z : Four × Four in 𝓝 (f 0,f 1), causalPiece A.metric A.times z.1 z.2 := by
  let path : (Four × Four) × ℝ → Four := fun z => f z.2 +
    ((1-z.2) • (z.1.1-f 0) + z.2 • (z.1.2-f 1))
  let velocity : (Four × Four) × ℝ → Four := fun z => deriv f z.2 +
    (-(z.1.1-f 0) + (z.1.2-f 1))
  have hPath : Continuous path := (hf.continuous.comp continuous_snd).add
    (((continuous_const.sub continuous_snd).smul (continuous_fst.fst.sub continuous_const)).add
      (continuous_snd.smul (continuous_fst.snd.sub continuous_const)))
  have hVel : Continuous velocity := (hf.continuous_deriv_one.comp continuous_snd).add
    ((continuous_fst.fst.sub continuous_const).neg.add (continuous_fst.snd.sub continuous_const))
  have hCheck : ∀ᶠ z : Four × Four in 𝓝 (f 0,f 1), ∀ t ∈ Icc (0 : ℝ) 1,
      (path (z,t)).1 ∈ A.times ∧ 0 < (velocity (z,t)).1 ∧
      metricPair (A.metric (path (z,t))) (velocity (z,t)) (velocity (z,t)) < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    obtain ⟨hStrip,hDate,hTime⟩ := hCone t ht
    have hp : path ((f 0,f 1),t) = f t := by simp [path]
    have hv : velocity ((f 0,f 1),t) = deriv f t := by simp [velocity]
    have hMetric : ContinuousAt (fun z => metricPair (A.metric (path z)) (velocity z) (velocity z))
        ((f 0,f 1),t) := by
      have hA := (hS.times_open.prod (isOpen_univ : IsOpen (univ : Set Space3))).mem_nhds
        (show f t ∈ A.times ×ˢ univ from ⟨hStrip,mem_univ _⟩)
      have hAt := metricPair_continuousAt_with_tangent (g := A.metric)
        (fun i j => (hS.metric_smooth i j).continuousOn.continuousAt hA) (deriv f t)
      exact hAt.comp_of_eq (f := fun z : (Four × Four) × ℝ => (path z,velocity z))
        (hPath.prodMk hVel).continuousAt (Prod.ext hp hv)
    have h1 : ∀ᶠ z in 𝓝 ((f 0,f 1),t), (path z).1 ∈ A.times :=
      hPath.fst.continuousAt.tendsto.eventually (hS.times_open.mem_nhds (hp.symm ▸ hStrip))
    have h2 : ∀ᶠ z in 𝓝 ((f 0,f 1),t), 0 < (velocity z).1 :=
      hVel.fst.continuousAt.tendsto.eventually (p := fun x : ℝ => 0 < x)
        (isOpen_Ioi.mem_nhds (hv.symm ▸ hDate))
    have h3 : ∀ᶠ z in 𝓝 ((f 0,f 1),t),
        metricPair (A.metric (path z)) (velocity z) (velocity z) < 0 :=
      hMetric.tendsto.eventually (p := fun x : ℝ => x < 0)
        (isOpen_Iio.mem_nhds (by simpa only [hp,hv,mem_Iio] using hTime))
    exact h1.and (h2.and h3)
  filter_upwards [hCheck] with z hz
  refine ⟨fun t => path (z,t),by simp [path],by simp [path],?_,?_⟩
  · change ContDiff ℝ 1 (fun t : ℝ => f t + ((1-t) • (z.1-f 0) + t • (z.2-f 1)))
    have h₁ : ContDiff ℝ 1 (fun t : ℝ => (1-t) • (z.1-f 0)) :=
      (contDiff_const.sub contDiff_id).smul contDiff_const
    have h₂ : ContDiff ℝ 1 (fun t : ℝ => t • (z.2-f 1)) := contDiff_id.smul contDiff_const
    exact hf.add (h₁.add h₂)
  · intro t ht
    have hD : HasDerivAt (fun s => path (z,s)) (velocity (z,t)) t := by
      have hOne : HasDerivAt (fun s : ℝ => 1-s) (-1) t := (hasDerivAt_id t).const_sub 1
      have hF := ((hf.differentiable one_ne_zero) t).hasDerivAt
      have hh := hF.add ((hOne.smul_const (z.1-f 0)).add ((hasDerivAt_id t).smul_const (z.2-f 1)))
      simp only [neg_smul,one_smul] at hh
      exact hh.congr_of_eventuallyEq (Eventually.of_forall (fun _ => rfl))
    rw [hD.deriv]
    exact ⟨(hz t ht).1,(hz t ht).2.1.le,(hz t ht).2.2.le⟩

end QG.Scalar.Geometry
