import QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff
import QG.Scalar.Geometry.Dirichlet.StrongSlot

/-! Realization of smooth spatial functions in the strong scalar completion. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

theorem tendsto_cutoffDerivative {f : Function3} {g : ℕ → Test} {a : List Axis}
    (ha : MemLp (spatialDerivative f a) 2 volume)
    (h : Tendsto (fun n => lpNorm (spatialDerivative f a - spatialDerivative (g n) a) 2 volume)
      atTop (𝓝 0)) :
    Tendsto (fun n => (testDerivatives a (g n)).toLp 2 volume)
      atTop (𝓝 (ha.toLp (spatialDerivative f a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply h.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [dist_comm, dist_eq_norm]
  have hg : MemLp (spatialDerivative (g n) a) 2 volume := by
    rw [← testDerivatives_apply]
    exact (testDerivatives a (g n)).memLp 2 volume
  have he : (testDerivatives a (g n)).toLp 2 volume = hg.toLp (spatialDerivative (g n) a) := by
    apply Lp.ext
    exact ((testDerivatives a (g n)).coeFn_toLp 2 volume).trans
      ((Filter.EventuallyEq.of_eq (testDerivatives_apply a (g n))).trans hg.coeFn_toLp.symm)
  rw [he, ← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

private theorem scalarJets_coordinate (g : Test) (a : Orders 2) (i j : Axis) :
    scalarJets 2 g a (i, j) =
      if j = 0 then (testDerivatives (i :: List.ofFn a.2) g).toLp 2 volume else 0 := by
  rw [scalarJets_apply]
  change scalarL2 ((if j = 0 then testD i else 0) (testDerivatives (List.ofFn a.2) g)) = _
  by_cases h : j = 0
  · simp only [ite_eq_left h]
    rfl
  · simp [h]

/-- The scalar completion contains every smooth L⁶ representative with
the ordered derivatives of orders one through three in L². -/
theorem exists_scalar_of_smooth (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (h6 : MemLp f 6 volume)
    (h2 : ∀ a : List Axis, 0 < a.length → a.length ≤ 3 → MemLp (spatialDerivative f a) 2 volume) :
    ∃ u : ScalarCompletion 2, (∀ x, scalarDerivativeBCF [] (by simp) u x = f x) ∧
      ∀ (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3),
        ⇑(scalarDerivativeL2 a h₀ h₃ u) =ᵐ[volume] spatialDerivative f a := by
  obtain ⟨g, hlim, hloc⟩ := exists_scalar_cutoff f hf h6 h2
  let L (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3) : RealL2 :=
    (h2 a h₀ h₃).toLp (spatialDerivative f a)
  have hL (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3) :
      Tendsto (fun n => (testDerivatives a (g n)).toLp 2 volume) atTop (𝓝 (L a h₀ h₃)) :=
    tendsto_cutoffDerivative (h2 a h₀ h₃) (hlim a h₀ h₃)
  let J : Jets 2 := WithLp.toLp 2 fun a : Orders 2 => WithLp.toLp 2 fun ij : Axis × Axis =>
    if ij.2 = 0 then L (ij.1 :: List.ofFn a.2) (by simp) (by
      simp only [List.length_cons, List.length_ofFn]; omega) else 0
  have hJ : Tendsto (fun n => scalarJets 2 (g n)) atTop (𝓝 J) := by
    apply (PiLp.homeomorph 2 (fun _ : Orders 2 => TensorL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro a
    apply (PiLp.homeomorph 2 (fun _ : Axis × Axis => RealL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    rintro ⟨i, j⟩
    have h₀ : 0 < (i :: List.ofFn a.2).length := by simp
    have h₃ : (i :: List.ofFn a.2).length ≤ 3 := by
      simp only [List.length_cons, List.length_ofFn]
      omega
    change Tendsto (fun n => scalarJets 2 (g n) a (i,j)) atTop
      (𝓝 (if j = 0 then L (i :: List.ofFn a.2) h₀ h₃ else 0))
    simp only [scalarJets_coordinate]
    by_cases h : j = 0
    · simpa only [ite_eq_left h] using hL (i :: List.ofFn a.2) h₀ h₃
    · simp only [ite_eq_right h]
      exact tendsto_const_nhds
  have hmem : J ∈ scalarSpace 2 :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hJ
      (Eventually.of_forall fun n => Submodule.le_topologicalClosure _ ⟨g n, rfl⟩)
  let u : ScalarCompletion 2 := ⟨J, hmem⟩
  have hu : Tendsto (fun n => includeScalar 2 (g n)) atTop (𝓝 u) :=
    Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr hJ
  refine ⟨u, ?_, ?_⟩
  · intro x
    have hc : Continuous (fun v : ScalarCompletion 2 => scalarDerivativeBCF [] (by simp) v x) :=
      (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp
        (scalarDerivativeBCF [] (by simp)).continuous
    apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hu)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hloc x] with n hn
    exact hn.eq_of_nhds.symm.trans (congrFun (scalarDerivativeBCF_test [] (by simp) (g n)).symm x)
  · intro a h₀ h₃
    have hu₂ := (scalarDerivativeL2 a h₀ h₃).continuous.continuousAt.tendsto.comp hu
    have hEq : scalarDerivativeL2 a h₀ h₃ u = L a h₀ h₃ :=
      tendsto_nhds_unique hu₂ (by
        simpa only [Function.comp_def, scalarDerivativeL2_test] using hL a h₀ h₃)
    rw [hEq]
    exact (h2 a h₀ h₃).coeFn_toLp

end QG.Scalar.Geometry.Dirichlet
