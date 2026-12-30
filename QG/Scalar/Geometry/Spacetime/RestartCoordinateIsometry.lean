import QG.Scalar.Geometry.Spacetime.ChartComparison
import QG.Scalar.Geometry.Spacetime.RestartChartPullback

/-! Returning a local restart isometry from the common chart to the
original coordinates of the two developments. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open ScalarModel Canonical.CommonDevelopment Gauge

theorem smooth_openPartialHomeomorph_trans (C D : OpenPartialHomeomorph Four Four)
    {n : ℕ} (hC : ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target)
    (hD : ContDiffOn ℝ n D D.source ∧ ContDiffOn ℝ n D.symm D.target) :
    ContDiffOn ℝ n (C.trans D) (C.trans D).source ∧
      ContDiffOn ℝ n (C.trans D).symm (C.trans D).target :=
  ⟨hD.1.comp (hC.1.mono inter_subset_left) (fun _ hp => hp.2),
    hC.2.comp (hD.2.mono inter_subset_left) (fun _ hp => hp.2)⟩

/-- Equality of pulled metrics and scalars gives the corresponding
coordinate transition as a local field-preserving isometry. -/
theorem chart_transition_isometry (C D : OpenPartialHomeomorph Four Four)
    (hC : ContDiffOn ℝ 1 C C.source ∧ ContDiffOn ℝ 1 C.symm C.target)
    (hD : ContDiffOn ℝ 1 D D.source ∧ ContDiffOn ℝ 1 D.symm D.target)
    {g k : Metric4} {φ ψ : Function4}
    (hEq : EqOn (pullMetric C.symm g) (pullMetric D.symm k) (C.target ∩ D.target))
    (hScalar : EqOn (φ ∘ C.symm) (ψ ∘ D.symm) (C.target ∩ D.target)) :
    let E := C.trans D.symm
    (∀ p ∈ E.source, φ p = ψ (E p)) ∧
    ∀ p ∈ E.source, ∀ v w, metricPair (g p) v w =
      metricPair (k (E p)) (fderiv ℝ E p v) (fderiv ℝ E p w) := by
  intro E
  refine ⟨fun p hp => ?_,fun p hp v w => ?_⟩
  · have h := hScalar (show C p ∈ C.target ∩ D.target from ⟨C.map_source hp.1,hp.2⟩)
    change φ (C.symm (C p)) = ψ (D.symm (C p)) at h
    rw [C.left_inv hp.1] at h
    exact h
  · have hpU : C p ∈ C.target ∩ D.target := ⟨C.map_source hp.1,hp.2⟩
    have hCa := (hC.1.contDiffAt (C.open_source.mem_nhds hp.1)).differentiableAt one_ne_zero
    have hDa := (hD.2.contDiffAt (D.open_target.mem_nhds hp.2)).differentiableAt one_ne_zero
    have he := congrArg (fun M => metricPair M (fderiv ℝ C p v) (fderiv ℝ C p w)) (hEq hpU)
    rw [metricPair_of_pullMetric, metricPair_of_pullMetric, C.left_inv hp.1,
      jacobian_inverse_apply C hC.1 hC.2 hp.1, jacobian_inverse_apply C hC.1 hC.2 hp.1] at he
    have hDer : fderiv ℝ E p = (fderiv ℝ D.symm (C p)).comp (fderiv ℝ C p) :=
      (hDa.hasFDerivAt.comp p hCa.hasFDerivAt).fderiv
    rw [hDer]
    exact he

/-- At a common marked point, two normalized charts with identical inverse
Jacobians have the identity first jet as a transition. -/
theorem restartChart_transition_jet {C D : OpenPartialHomeomorph Four Four}
    (hC : ContDiffOn ℝ 1 C C.source ∧ ContDiffOn ℝ 1 C.symm C.target)
    (hD : ContDiffOn ℝ 1 D D.source ∧ ContDiffOn ℝ 1 D.symm D.target)
    {q : Four} (hSrc : q ∈ C.source ∩ D.source) (hCq : C q = q) (hDq : D q = q)
    (hJet : fderiv ℝ C.symm q = fderiv ℝ D.symm q) :
    (D.symm : Four → Four) (C q) = q ∧
      fderiv ℝ ((D.symm : Four → Four) ∘ C) q = ContinuousLinearMap.id ℝ Four := by
  have hd := D.left_inv hSrc.2
  rw [hDq] at hd
  refine ⟨(congrArg (D.symm : Four → Four) hCq).trans hd,?_⟩
  have hqt : q ∈ D.target := hDq ▸ D.map_source hSrc.2
  have hDC := (hD.2.contDiffAt (D.open_target.mem_nhds hqt)).differentiableAt one_ne_zero
  have hCC := (hC.1.contDiffAt (C.open_source.mem_nhds hSrc.1)).differentiableAt one_ne_zero
  have hDC' : DifferentiableAt ℝ D.symm (C q) := hCq.symm ▸ hDC
  have hDer := (hDC'.hasFDerivAt.comp q hCC.hasFDerivAt).fderiv
  rw [hDer,hCq,← hJet]
  apply ContinuousLinearMap.ext
  intro v
  have he := jacobian_inverse_apply C hC.1 hC.2 hSrc.1 v
  rw [hCq] at he
  exact he


/-- The transition between matched harmonic charts fixes every point of
their common Cauchy slice and has the identity differential there. -/
theorem matched_restart_transition_jet {g k : Metric4} {S S' : Set Four} {r : Space3}
    {C D : OpenPartialHomeomorph Four Four}
    (hC : RestartHarmonicChart g S r C) (hD : RestartHarmonicChart k S' r D)
    {T : Set Space3} (hT : IsOpen T) {w : Space3} (hw : w ∈ T)
    (hSrc : ∀ u ∈ T, (0,u) ∈ C.source ∩ D.source)
    (hMatch : ∀ u ∈ T, g (0,u) = k (0,u)) :
    D.symm (C (0,w)) = (0,w) ∧
      fderiv ℝ ((D.symm : Four → Four) ∘ C) (0,w) = ContinuousLinearMap.id ℝ Four := by
  have hForwardC (u : Space3) (hu : u ∈ T) := hC.forward u (hSrc u hu).1
  have hForwardD (u : Space3) (hu : u ∈ T) := hD.forward u (hSrc u hu).2
  have hBackC (u : Space3) (hu : u ∈ T) : C.symm (0,u) = (0,u) :=
    (congrArg (C.symm : Four → Four) (hForwardC u hu).symm).trans (C.left_inv (hSrc u hu).1)
  have hBackD (u : Space3) (hu : u ∈ T) : D.symm (0,u) = (0,u) :=
    (congrArg (D.symm : Four → Four) (hForwardD u hu).symm).trans (D.left_inv (hSrc u hu).2)
  have hCt : (0,w) ∈ C.target := hForwardC w hw ▸ C.map_source (hSrc w hw).1
  have hDt : (0,w) ∈ D.target := hForwardD w hw ▸ D.map_source (hSrc w hw).2
  have hInv := fderiv_invCharts_eq
    (((hC.smooth 1).2.contDiffAt (C.open_target.mem_nhds hCt)).differentiableAt one_ne_zero)
    (((hD.smooth 1).2.contDiffAt (D.open_target.mem_nhds hDt)).differentiableAt one_ne_zero)
    ((show ∀ᶠ u in 𝓝 w, u ∈ T from hT.mem_nhds hw).mono
      fun u hu => (hBackC u hu).trans (hBackD u hu).symm)
    (by rw [hC.inverse_normal w (hSrc w hw).1, hD.inverse_normal w (hSrc w hw).2, hMatch w hw])
  exact restartChart_transition_jet (hC.smooth 1) (hD.smooth 1) (hSrc w hw)
    (hForwardC w hw) (hForwardD w hw) hInv

end QG.Scalar.Geometry
