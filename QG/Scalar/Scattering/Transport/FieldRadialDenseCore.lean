import QG.Scalar.Scattering.Radial.RadialProduct
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Closed strong convergence domains and density of regular radial tests. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace QG.Scalar.Scattering

/-- A nonconstant real analytic phase on the line has nonzero derivative
almost everywhere. -/
theorem fieldAnalytic_deriv_ae_ne_zero {E : ℝ → ℝ} (hE : AnalyticOnNhd ℝ E univ)
    (hnon : ∃ x, E x ≠ E 0) : ∀ᵐ x : ℝ ∂volume, deriv E x ≠ 0 := by
  have hd : Differentiable ℝ E := differentiableOn_univ.mp hE.differentiableOn
  obtain ⟨x, hx⟩ : ∃ x, deriv E x ≠ 0 := by
    by_contra! hz
    obtain ⟨y, hy⟩ := hnon
    exact hy (is_const_of_deriv_eq_zero hd hz y 0)
  have hae : ae (volume : Measure ℝ) ≤ codiscrete ℝ := by
    simpa only [Measure.restrict_univ, Filter.codiscrete] using
      (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ)
  exact hae (hE.deriv.preimage_zero_mem_codiscrete hx)

private def fieldConvergenceSpace {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : ι → H →L[ℂ] H) (l : Filter ι) : Submodule ℂ H where
  carrier := {u | ∃ v, Tendsto (fun t => A t u) l (𝓝 v)}
  zero_mem' := ⟨0, by simpa only [map_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : H)) l (𝓝 0))⟩
  add_mem' := by
    rintro u v ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by simpa only [map_add] using hx.add hy⟩
  smul_mem' := by
    rintro a u ⟨x, hx⟩
    exact ⟨a • x, by simpa only [map_smul] using hx.const_smul a⟩

private theorem fieldConvergenceSpace_closed {ι H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (A : ι → H →L[ℂ] H) (l : Filter ι) [l.NeBot] (C : ℝ≥0)
    (hC : ∀ t, ‖A t‖₊ ≤ C) :
    IsClosed (fieldConvergenceSpace A l : Set H) := by
  let B (s : ι × ι) := A s.1 - A s.2
  have heq : (fieldConvergenceSpace A l : Set H) =
      {u | Tendsto (fun s => B s u) (l ×ˢ l) (𝓝 0)} := by
    ext u
    change (∃ v, Tendsto (fun t => A t u) l (𝓝 v)) ↔
      Tendsto (fun s : ι × ι => A s.1 u - A s.2 u) (l ×ˢ l) (𝓝 0)
    rw [← cauchy_map_iff_exists_tendsto, IsUniformAddGroup.cauchy_map_iff_tendsto]
    exact and_iff_right (inferInstance : l.NeBot)
  rw [heq]
  refine Equicontinuous.isClosed_setOfPred_tendsto ?_ continuous_const
  refine (LipschitzWith.uniformEquicontinuous _ (C + C) fun s => (B s).lipschitzWith.weaken ?_).equicontinuous
  exact (nnnorm_sub_le _ _).trans (add_le_add (hC s.1) (hC s.2))

private theorem fieldRegularTests_eq_top (K : Submodule ℂ RadialScalarL2)
    (hc : IsClosed (K : Set RadialScalarL2)) {E : ℝ → ℝ} (hE : Continuous (deriv E))
    (hae : ∀ᵐ x : ℝ ∂volume, deriv E x ≠ 0)
    (htest : ∀ {a b : ℝ}, a < b → (∀ y ∈ Icc a b, deriv E y ≠ 0) →
      ∀ (u : RadialScalarL2) {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
        (∀ y ∉ Ioo a b, f y = 0) → ((u : ℝ → ℂ) =ᵐ[volume] f) → u ∈ K) :
    K = ⊤ := by
  have : CompleteSpace K := hc.completeSpace_coe
  have hiff : Kᗮ = ⊥ ↔ K = ⊤ := Submodule.orthogonal_eq_bot_iff
  refine hiff.mp ((Submodule.eq_bot_iff _).mpr ?_)
  intro w hw
  have hwLoc := ((Lp.memLp w).locallyIntegrable (by norm_num)).locallyIntegrableOn
  have hlocal {a b : ℝ} (hab : a < b) (h : ∀ y ∈ Icc a b, deriv E y ≠ 0) :
      ∀ᵐ y : ℝ ∂volume, y ∈ Ioo a b → w y = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hwLoc (Ioo a b)) ?_
    intro g hg hcg hs
    let f (x : ℝ) : ℂ := g x
    have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hg
    have hcf : HasCompactSupport f := hcg.comp_left Complex.ofReal_zero
    have hfm : MemLp f 2 (volume : Measure ℝ) := hf.continuous.memLp_of_hasCompactSupport hcf
    let v := hfm.toLp f
    have hvae : (v : ℝ → ℂ) =ᵐ[volume] f := hfm.coeFn_toLp
    have hfs (x : ℝ) (hx : x ∉ Ioo a b) : f x = 0 :=
      congrArg Complex.ofReal (image_eq_zero_of_notMem_tsupport fun hx' => hx (hs hx'))
    have hv : v ∈ K := htest hab h v hf hfs hvae
    have hvw := K.inner_right_of_mem_orthogonal hv hw
    rw [L2.inner_def] at hvw
    refine (integral_congr_ae (hvae.mono fun x hx => ?_)).trans hvw
    change g x • w x = ⟪v x, w x⟫_ℂ
    rw [hx, RCLike.inner_apply', Complex.real_smul]
    simp only [f, Complex.conj_ofReal]
  let D := {x : ℝ | deriv E x ≠ 0}
  have hD : IsOpen D := isOpen_ne.preimage hE
  have hcover (x : D) : ∃ a b : ℝ, x.val ∈ Ioo a b ∧ Icc a b ⊆ D := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds x.property)
    refine ⟨x.val - r/2, x.val + r/2, ⟨by linarith, by linarith⟩, ?_⟩
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  choose a b hmem hsub using hcover
  let U (x : D) := Ioo (a x) (b x)
  obtain ⟨J, hJ, hUnion⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U (fun _ => isOpen_Ioo)
  have : Countable J := hJ.to_subtype
  have hAll : ∀ᵐ y : ℝ ∂volume, ∀ j : J, y ∈ U j.val → w y = 0 := by
    apply ae_all_iff.mpr
    intro j
    exact hlocal ((hmem j.val).1.trans (hmem j.val).2) (fun y hy => hsub j.val hy)
  apply Lp.ext
  filter_upwards [hAll, hae, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with y hy hyD hy0
  have hyU : y ∈ ⋃ x, U x := mem_iUnion.mpr ⟨⟨y, hyD⟩, hmem ⟨y, hyD⟩⟩
  rw [← hUnion] at hyU
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hyU
  exact (hy ⟨j, hj⟩ hyj).trans hy0.symm

end QG.Scalar.Scattering
