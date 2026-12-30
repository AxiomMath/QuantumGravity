import QG.Scalar.Geometry.ForwardRates.ForwardPhaseReadout
import QG.Scalar.Geometry.MassVariation.MassRayTimeDifference
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak differentiation of physical spatial slopes on the original slab. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff Interval

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel
open private timeQuotient_eq_integral from QG.Scalar.Geometry.MassVariation.MassRayTimeDifference

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Uniformly bounded spatial L² slopes can be tested against every L²
functional. On compactly supported smooth tests the limit is determined by
the pointwise slope and a uniform bound on its support. -/
theorem forward_l2_weak_slope {t : ℝ} (U : ℝ → RadialLinearL2)
    (Q : ℝ → Function3) (D : Function3) (hD : MemLp D 2 volume)
    (hU : ∀ᶠ s in 𝓝[≠] t, (U s : Function3) =ᵐ[volume] Q s)
    {C : ℝ} (hC : ∀ᶠ s in 𝓝[≠] t, ‖U s‖ ≤ C)
    (hLocal : ∀ K : Set Space3, IsCompact K → ∃ B ≥ (0 : ℝ),
      ∀ᶠ s in 𝓝[≠] t, ∀ x ∈ K, ‖Q s x‖ ≤ B)
    (hLimit : ∀ x, Tendsto (fun s => Q s x) (𝓝[≠] t) (𝓝 (D x)))
    (L : RadialLinearL2 →L[ℝ] ℝ) :
    Tendsto (fun s => L (U s)) (𝓝[≠] t) (𝓝 (L (hD.toLp D))) := by
  let V : RadialLinearL2 := hD.toLp D
  let T : RadialLinearL2 := (InnerProductSpace.toDual ℝ RadialLinearL2).symm L
  have hTest : ∀ v : RadialLinearL2, ⟪T,v⟫_ℝ = L v :=
    fun v => InnerProductSpace.toDual_symm_apply
  suffices hWeak : ∀ v : RadialLinearL2,
      Tendsto (fun s => ⟪v,U s⟫_ℝ) (𝓝[≠] t) (𝓝 ⟪v,V⟫_ℝ) by
    simpa only [hTest,V] using hWeak T
  have hDense : Dense {v : RadialLinearL2 | ∃ F : Space3 → ℝ,
      (v : Function3) =ᵐ[volume] F ∧ HasCompactSupport F ∧ ContDiff ℝ ∞ F} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num)
  have hCompact (v : RadialLinearL2) (F : Function3)
      (hv : (v : Function3) =ᵐ[volume] F) (hF : HasCompactSupport F) (hs : ContDiff ℝ ∞ F) :
      Tendsto (fun s => ⟪v,U s⟫_ℝ) (𝓝[≠] t) (𝓝 ⟪v,V⟫_ℝ) := by
    obtain ⟨B,hB,hBound⟩ := hLocal (tsupport F) hF
    have hFun (s : ℝ) (he : (U s : Function3) =ᵐ[volume] Q s) :
        ⟪v,U s⟫_ℝ = ∫ x, F x * Q s x := by
      rw [L2.inner_def]
      exact integral_congr_ae ((hv.and he).mono fun x ⟨hf,hu⟩ => by
        simp only [hu,hf,Real.inner_apply])
    have hV : ⟪v,V⟫_ℝ = ∫ x, F x * D x := by
      rw [L2.inner_def]
      exact integral_congr_ae ((hv.and hD.coeFn_toLp).mono fun x ⟨hf,hu⟩ => by
        simp only [V,hu,hf,Real.inner_apply])
    rw [hV]
    have hInt : Tendsto (fun s => ∫ x, F x * Q s x) (𝓝[≠] t)
        (𝓝 (∫ x, F x * D x)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖ * B)
      · filter_upwards [hU] with s he
        exact (hs.continuous.aestronglyMeasurable).mul
          (((Lp.memLp (U s)).aestronglyMeasurable).congr he)
      · filter_upwards [hBound] with s hb
        refine .of_forall fun x => ?_
        by_cases hx : x ∈ tsupport F
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hx]
      · exact (hs.continuous.integrable_of_hasCompactSupport hF).norm.mul_const B
      · exact .of_forall fun x => (hLimit x).const_mul (F x)
    exact hInt.congr' (hU.mono fun s he => (hFun s he).symm)
  intro v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := max C 0 + ‖V‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨u,⟨F,hu,hF,hs⟩,hDist⟩ := Metric.mem_closure_iff.mp
    (hDense v) (ε / (3 * M)) (by positivity)
  have hApprox : ‖v-u‖ < ε / (3 * M) := by simpa only [dist_eq_norm] using hDist
  filter_upwards [hC, Metric.tendsto_nhds.mp (hCompact u F hu hF hs) (ε/3) (by positivity)]
    with s hUbound hClose
  have hL : ‖⟪v-u,U s⟫_ℝ‖ < ε/3 := by
    refine (norm_inner_le_norm _ _).trans_lt ?_
    calc
      ‖v-u‖ * ‖U s‖ ≤ ‖v-u‖ * M :=
        mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [le_max_left C 0,norm_nonneg V])
          (norm_nonneg _)
      _ < ε/3 := by
        nlinarith [(lt_div_iff₀ (by positivity : 0 < 3*M)).mp hApprox]
  have hR : ‖⟪v-u,V⟫_ℝ‖ < ε/3 := by
    refine (norm_inner_le_norm _ _).trans_lt ?_
    calc
      ‖v-u‖ * ‖V‖ ≤ ‖v-u‖ * M :=
        mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [le_max_right C 0]) (norm_nonneg _)
      _ < ε/3 := by
        nlinarith [(lt_div_iff₀ (by positivity : 0 < 3*M)).mp hApprox]
  rw [dist_eq_norm] at hClose ⊢
  have hSplit : ⟪v,U s⟫_ℝ - ⟪v,V⟫_ℝ =
      (⟪v-u,U s⟫_ℝ + (⟪u,U s⟫_ℝ - ⟪u,V⟫_ℝ)) - ⟪v-u,V⟫_ℝ := by
    rw [inner_sub_left,inner_sub_left]
    ring
  rw [hSplit]
  calc
    _ ≤ (‖⟪v-u,U s⟫_ℝ‖ + ‖⟪u,U s⟫_ℝ - ⟪u,V⟫_ℝ‖) + ‖⟪v-u,V⟫_ℝ‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

/-- A native pointwise time rate with a uniform spatial L² bound gives
the weak limit of the normalized physical difference on the same slab. -/
theorem forward_l2_tested_time_slope {K : Set ℝ} {t C : ℝ}
    (hK : IsCompact K) (hc : Convex ℝ K) (ht : K ∈ 𝓝 t)
    {F D : ℝ → Function3}
    (hDer : ∀ s ∈ K, ∀ x, HasDerivAt (fun u => F u x) (D s x) s)
    (hCont : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (K ×ˢ univ))
    (hC : 0 ≤ C)
    (hRate : ∀ s ∈ K, MemLp (D s) 2 volume ∧ lpNorm (D s) 2 volume ≤ C)
    (U : ℝ → RadialLinearL2)
    (hU : ∀ᶠ s in 𝓝[≠] t, (U s : Function3) =ᵐ[volume] fun x => slope (fun r => F r x) t s)
    (L : RadialLinearL2 →L[ℝ] ℝ) :
    Tendsto (fun s => L (U s)) (𝓝[≠] t)
      (𝓝 (L ((hRate t (mem_of_mem_nhds ht)).1.toLp (D t)))) := by
  let Q (s : ℝ) := timeQuotient F (s-t) t
  have hEq (s : ℝ) (x : Space3) : Q s x = slope (fun r => F r x) t s := by
    rw [slope_def_field]
    simp only [Q,timeQuotient,show t + (s-t) = s from by ring]
  have htK := mem_of_mem_nhds ht
  have hSeg {s : ℝ} (hs : s ∈ K) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : t + (s-t)*u ∈ K := by
    convert hc htK hs (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u) using 1
    simp only [smul_eq_mul]
    ring
  have hUK : ∀ᶠ s in 𝓝[≠] t, (U s : Function3) =ᵐ[volume] Q s :=
    hU.mono fun s hs => hs.trans (.of_forall fun x => (hEq s x).symm)
  refine forward_l2_weak_slope U Q (D t) (hRate t htK).1 hUK (C := C) ?_ ?_ (fun x => ?_) L
  · filter_upwards [hUK,nhdsWithin_le_nhds ht,self_mem_nhdsWithin (s := ({t}ᶜ : Set ℝ))]
      with s hs hsK hn
    have hBound := timeQuotient_memLp_bound hC (sub_ne_zero.mpr hn) (hSeg hsK) hDer hCont hRate
    rw [Lp.norm_def,eLpNorm_congr_ae hs,toReal_eLpNorm]
    exact hBound.2
  · intro S hS
    obtain ⟨B,hB⟩ := (hK.prod hS).bddAbove_image (hCont.norm.mono (prod_mono_right (subset_univ S)))
    refine ⟨max B 0,le_max_right _ _,?_⟩
    filter_upwards [nhdsWithin_le_nhds ht,self_mem_nhdsWithin (s := ({t}ᶜ : Set ℝ))]
      with s hs hn
    intro x hx
    have hRateBound (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        ‖D (t+(s-t)*u) x‖ ≤ max B 0 :=
      (hB ⟨(t+(s-t)*u,x), ⟨hSeg hs u hu,hx⟩,rfl⟩).trans (le_max_left _ _)
    have hPath : Continuous (fun u : ℝ => (t+(s-t)*u,x)) := by fun_prop
    have hAlong := hCont.comp hPath.continuousOn
      (fun u hu => ⟨hSeg hs u hu,mem_univ x⟩)
    have hInt := timeQuotient_eq_integral (sub_ne_zero.mpr hn) x
      (fun u hu => hDer _ (hSeg hs u hu) x) hAlong
    change ‖timeQuotient F (s-t) t x‖ ≤ max B 0
    rw [hInt,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    simpa only [sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (fun u hu => hRateBound u (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hu))
  · simpa only [hEq] using hasDerivAt_iff_tendsto_slope.mp (hDer t htK x)

end QG.Scalar.Geometry.Dirichlet
