import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Continuous directional derivatives along a finite basis give the total derivative. -/

noncomputable section
open Asymptotics Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2500000

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem directional_segment_remainder {O : Set E} {f g : E → V} {x e : E}
    (ho : IsOpen O) (hx : x ∈ O) (hg : ContinuousOn g O)
    (hd : ∀ y ∈ O, HasDerivAt (fun h : ℝ => f (y + h • e)) (g y) 0)
    {p : E → E} (hp : Tendsto p (𝓝 x) (𝓝 x)) {a : E → ℝ} (ha : Tendsto a (𝓝 x) (𝓝 0)) :
    (fun y => f (p y + a y • e) - f (p y) - a y • g x) =o[𝓝 x] a := by
  let z (u : E × ℝ) := p u.1 + u.2 • e
  have hz : Tendsto z (𝓝 x ×ˢ 𝓝 0) (𝓝 x) := by
    have hfst := hp.comp (tendsto_fst : Tendsto Prod.fst (𝓝 x ×ˢ 𝓝 (0 : ℝ)) (𝓝 x))
    have hsnd := (tendsto_snd : Tendsto Prod.snd (𝓝 x ×ˢ 𝓝 (0 : ℝ)) (𝓝 0))
    simpa only [z, Function.comp_apply, zero_smul, add_zero] using hfst.add (hsnd.smul tendsto_const_nhds)
  have hD : ∀ᶠ u : E × ℝ in 𝓝 x ×ˢ 𝓝 0,
      HasFDerivWithinAt (fun t : ℝ => f (p u.1 + t • e))
        (ContinuousLinearMap.toSpanSingleton ℝ (g (z u))) univ u.2 := by
    filter_upwards [hz.eventually (ho.mem_nhds hx)] with u hu
    have hd₀ := hd (z u) hu
    have hline : HasDerivAt (fun t : ℝ => t - u.2) 1 u.2 := (hasDerivAt_id' u.2).sub_const _
    have hd₁ := hd₀.scomp_of_eq u.2 hline (sub_self u.2).symm
    have heq : (fun t : ℝ => f (z u + t • e)) ∘ (fun t => t - u.2) =
        fun t : ℝ => f (p u.1 + t • e) := by
      funext t
      simp only [Function.comp_apply, z, sub_smul]
      congr 1
      abel
    rw [heq, one_smul] at hd₁
    exact hd₁.hasFDerivAt.hasFDerivWithinAt
  have hLift : Continuous (ContinuousLinearMap.toSpanSingleton ℝ : V → ℝ →L[ℝ] V) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ V).continuous
  have hC : Tendsto (fun u => ContinuousLinearMap.toSpanSingleton ℝ (g (z u)))
      (𝓝 x ×ˢ 𝓝 (0 : ℝ)) (𝓝 (ContinuousLinearMap.toSpanSingleton ℝ (g x))) :=
    hLift.continuousAt.tendsto.comp (((hg x hx).continuousAt (ho.mem_nhds hx)).tendsto.comp hz)
  rw [isLittleO_iff]
  intro ε hε
  have hB : ∀ᶠ u : E × ℝ in 𝓝 x ×ˢ 𝓝 0,
      ‖ContinuousLinearMap.toSpanSingleton ℝ (g (z u)) - ContinuousLinearMap.toSpanSingleton ℝ (g x)‖ < ε := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hC ε hε
  have hbound := hB.segment_of_prod_nhds tendsto_const_nhds ha (r := fun y t =>
    ‖ContinuousLinearMap.toSpanSingleton ℝ (g (z (y, t))) - ContinuousLinearMap.toSpanSingleton ℝ (g x)‖ < ε)
  have hder := hD.segment_of_prod_nhds tendsto_const_nhds ha (r := fun y t =>
    HasFDerivWithinAt (fun s : ℝ => f (p y + s • e))
      (ContinuousLinearMap.toSpanSingleton ℝ (g (z (y, t)))) univ t)
  filter_upwards [hder, hbound] with y hDy hBy
  have hc : Convex ℝ (segment ℝ 0 (a y)) := convex_segment _ _
  simpa only [zero_smul, add_zero, sub_zero, ContinuousLinearMap.toSpanSingleton_apply] using
    hc.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun t ht => (hDy t ht).mono (subset_univ _)) (fun t ht => (hBy t ht).le)
      (left_mem_segment ℝ 0 (a y)) (right_mem_segment ℝ 0 (a y))

/-- The continuous derivatives along the members of a finite basis determine
the Fréchet derivative at every point of the open domain. -/
theorem hasFDerivAt_of_basis_directions {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) {O : Set E} {f : E → V} {g : ι → E → V}
    (ho : IsOpen O) (hg : ∀ i, ContinuousOn (g i) O)
    (hd : ∀ i y, y ∈ O → HasDerivAt (fun h : ℝ => f (y + h • b i)) (g i y) 0)
    {x : E} (hx : x ∈ O) :
    HasFDerivAt f ((b.constr ℝ (fun i => g i x)).toContinuousLinearMap) x := by
  classical
  let A := (b.constr ℝ (fun i => g i x)).toContinuousLinearMap
  have hAb (i : ι) : A (b i) = g i x := b.constr_basis ℝ _ i
  let coord (i : ι) := (b.coord i).toContinuousLinearMap
  let a (i : ι) (y : E) := coord i (y - x)
  let path (s : Finset ι) (y : E) := x + ∑ i ∈ s, a i y • b i
  have hac (i : ι) : Continuous (a i) := (coord i).continuous.comp (continuous_id.sub continuous_const)
  have ha (i : ι) : Tendsto (a i) (𝓝 x) (𝓝 0) := by
    simpa only [a, sub_self, map_zero] using (hac i).continuousAt (x := x) |>.tendsto
  have hp (s : Finset ι) : Tendsto (path s) (𝓝 x) (𝓝 x) := by
    have hc : Continuous (path s) := continuous_const.add
      (continuous_finsetSum _ fun i _ => (hac i).smul continuous_const)
    simpa only [path, a, sub_self, map_zero, zero_smul, Finset.sum_const_zero, add_zero] using
      hc.continuousAt (x := x) |>.tendsto
  have hcoeff (i : ι) : a i =O[𝓝 x] (fun y => y - x) := (coord i).isBigO_comp _ _
  have hpathFinal (y : E) : path Finset.univ y = y := by
    change x + ∑ i, b.repr (y - x) i • b i = y
    rw [b.sum_repr]
    abel
  have hpathStep (s : Finset ι) (i : ι) (hi : i ∉ s) (y : E) :
      path (insert i s) y = path s y + a i y • b i := by
    simp only [path, Finset.sum_insert hi]
    abel
  have h (s : Finset ι) :
      (fun y => f (path s y) - f x - A (path s y - x)) =o[𝓝 x] (fun y => y - x) := by
    induction s using Finset.induction_on with
    | empty => simp only [path, Finset.sum_empty, add_zero, sub_self, map_zero, isLittleO_zero]
    | @insert i s hi ih =>
      have hseg := (directional_segment_remainder ho hx (hg i) (hd i) (hp s) (ha i)).trans_isBigO (hcoeff i)
      apply (hseg.add ih).congr_left
      intro y
      have hAstep : A (path (insert i s) y - x) = A (path s y - x) + a i y • g i x := by
        rw [hpathStep s i hi, show path s y + a i y • b i - x = (path s y - x) + a i y • b i by abel,
          map_add, map_smul, hAb]
      change f (path s y + a i y • b i) - f (path s y) - a i y • g i x +
        (f (path s y) - f x - A (path s y - x)) = f (path (insert i s) y) - f x - A (path (insert i s) y - x)
      rw [hAstep, hpathStep s i hi]
      abel
  apply HasFDerivAt.of_isLittleO
  simpa only [hpathFinal] using h Finset.univ

end QG.Scalar.Geometry.Dirichlet
