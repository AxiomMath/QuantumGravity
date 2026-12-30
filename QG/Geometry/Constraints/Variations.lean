import QG.Geometry.Constraints.Spatial
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Parameter and spatial derivatives commute on the analytic profiles.
Use the closed graph of the spatial derivative in two supremum norms,
then pass to the quotient by that graph. -/

noncomputable section
open Filter
open scoped Topology BoundedContinuousFunction
namespace QG.Geometry
open ScalarModel

abbrev BoundedGradient := Space3 →ᵇ (Space3 →L[ℝ] ℝ)

def gradientGraph : Submodule ℝ (BoundedField × BoundedGradient) where
  carrier := {u | ∀ x, HasFDerivAt (⇑u.1) (u.2 x) x}
  add_mem' := fun {_ _} hf hg x => (hf x).fun_add (hg x)
  zero_mem' := fun x => hasFDerivAt_const 0 x
  smul_mem' := fun r _ hf x => (hf x).const_smul r

set_option synthInstance.maxHeartbeats 80000 in
theorem gradientGraph_closed : IsClosed (gradientGraph : Set (BoundedField × BoundedGradient)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u p hu ht x
  have h1 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    ((continuous_fst.tendsto p).comp ht)
  have h2 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    ((continuous_snd.tendsto p).comp ht)
  exact hasFDerivAt_of_tendstoUniformly h2
    (f := fun i => ⇑(u i).1) (fun i => hu i) h1.tendsto_at x

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E → Function3} {n d m : ℕ}

theorem variation_mem {u : E → F} (ha : AnalyticAt ℝ u 0) {S : Submodule ℝ F}
    (hc : IsClosed (S : Set F)) (hu : ∀ᶠ y in 𝓝 0, u y ∈ S) (v : Fin m → E) :
    iteratedFDeriv ℝ m u 0 v ∈ S := by
  have : IsClosed (S : Set F) := hc
  have he : S.mkQL ∘ u =ᶠ[𝓝 0] fun _ => 0 :=
    hu.mono fun _ hy => (Submodule.Quotient.mk_eq_zero S).mpr hy
  have hd := (he.iteratedFDeriv ℝ m).eq_of_nhds
  rw [S.mkQL.iteratedFDeriv_comp_left ha.contDiffAt le_rfl, iteratedFDeriv_fun_zero] at hd
  exact (Submodule.Quotient.mk_eq_zero S).mp (congrArg (fun A => A v) hd)

theorem variation_clm {u : E → F} (ha : AnalyticAt ℝ u 0) (v : Fin m → E)
    (M : F →L[ℝ] ℝ) (x : Space3) (he : (fun y => f y x) =ᶠ[𝓝 0] M ∘ u) :
    variation f v x = M (iteratedFDeriv ℝ m u 0 v) := by
  rw [variation, (he.iteratedFDeriv ℝ m).eq_of_nhds, M.iteratedFDeriv_comp_left ha.contDiffAt le_rfl]
  rfl

theorem axis_sum (w : Space3) : (∑ i, w i • axis i) = w := by
  simpa [axis] using (EuclideanSpace.basisFun Axis ℝ).sum_repr w

theorem fderiv_partialD (g : Function3) (x : Space3) :
    fderiv ℝ g x = ∑ i, partialD g i x • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) := by
  ext w
  rw [← axis_sum w, map_sum, axis_sum]
  simp only [map_smul, sum_apply, smul_apply,
    partialD, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Decay.bounded (hf : Decay d f) :
    ∃ F : E → BoundedField, AnalyticAt ℝ F 0 ∧ ∀ᶠ y in 𝓝 0, f y = ⇑(F y) := by
  obtain ⟨F, ha, hF⟩ := hf.weaken (Nat.zero_le d)
  simp only [weight_zero, one_mul] at hF
  exact ⟨_, ha, hF.mono fun _ hy => funext hy⟩

set_option backward.isDefEq.respectTransparency false in
theorem Profile.gradient (hf : Profile (n+1) d f) :
    ∃ G : E → BoundedGradient, AnalyticAt ℝ G 0 ∧
      ∀ᶠ y in 𝓝 0, fderiv ℝ (f y) = ⇑(G y) := by
  choose F ha he using fun i => (hf.diff i).bound.bounded
  let M (i : Axis) : BoundedField →L[ℝ] BoundedGradient := (ContinuousLinearMap.toSpanSingleton ℝ
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)).compLeftContinuousBounded Space3
  refine ⟨fun y => ∑ i, M i (F i y), ?_, ?_⟩
  · apply Finset.analyticAt_fun_sum
    intro i _
    have hm : AnalyticAt ℝ (M i) (F i 0) := ContinuousLinearMap.analyticAt (𝕜 := ℝ)
      (E := BoundedField) (F := BoundedGradient) (M i) (F i 0)
    exact hm.comp (ha i)
  filter_upwards [eventually_all.mpr he] with y hy
  funext x
  rw [fderiv_partialD, BoundedContinuousFunction.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun g : Function3 => g x • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)) (hy i)

theorem Profile.spatial_variation (hf : Profile (n+1) d f) (v : Fin m → E) :
    Differentiable ℝ (variation f v) ∧
      ∀ i, partialD (variation f v) i = variation (Geometry.diff i f) v := by
  obtain ⟨F, ha, hF⟩ := hf.bound.bounded
  obtain ⟨G, hb, hG⟩ := hf.gradient
  let u := fun y => (F y, G y)
  have hu : AnalyticAt ℝ u 0 := ha.prod hb
  have hg : ∀ᶠ y in 𝓝 0, u y ∈ gradientGraph := by
    filter_upwards [hF, hG, hf.smooth.differentiable] with y hy hy' hd x
    change HasFDerivAt (⇑(F y)) (G y x) x
    rw [← hy, ← show fderiv ℝ (f y) x = G y x from congrFun hy' x]
    exact (hd x).hasFDerivAt
  let p := iteratedFDeriv ℝ m u 0 v
  have hp : ∀ x, HasFDerivAt (⇑p.1) (p.2 x) x :=
    variation_mem hu gradientGraph_closed hg v
  have h₁ : variation f v = ⇑p.1 := by
    funext x
    let A : BoundedField × BoundedGradient →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ x) ∘L (ContinuousLinearMap.fst ℝ BoundedField BoundedGradient)
    refine variation_clm hu v A x ?_
    exact hF.mono fun _ hy => congrFun hy x
  rw [h₁]
  refine ⟨fun x => (hp x).differentiableAt, fun i => ?_⟩
  funext x
  rw [partialD, (hp x).fderiv]
  symm
  let A : BoundedField × BoundedGradient →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (axis i)) ∘L (BoundedContinuousFunction.evalCLM ℝ x) ∘L
      (ContinuousLinearMap.snd ℝ BoundedField BoundedGradient)
  refine variation_clm hu v A x ?_
  exact hG.mono fun _ hy => congrArg (fun g : Space3 →L[ℝ] ℝ => g (axis i)) (congrFun hy x)

theorem Profile.smooth_variation (hf : Profile n d f) (v : Fin m → E) :
    ContDiff ℝ n (variation f v) := by
  induction n generalizing d f with
  | zero =>
    obtain ⟨F, ha, he⟩ := hf.bound.bounded
    have hv : variation f v = ⇑(iteratedFDeriv ℝ m F 0 v) := by
      funext x
      exact variation_clm ha v (BoundedContinuousFunction.evalCLM ℝ x) x
        (he.mono fun _ hy => congrFun hy x)
    rw [hv, Nat.cast_zero, contDiff_zero]
    exact BoundedContinuousFunction.continuous _
  | succ n ih =>
    obtain ⟨hd, he⟩ := hf.spatial_variation v
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨hd, by simp, ?_⟩
    rw [funext (fderiv_partialD (variation f v))]
    apply ContDiff.sum
    intro i _
    rw [he]
    exact (ih (hf.diff i)).smul contDiff_const

end QG.Geometry
