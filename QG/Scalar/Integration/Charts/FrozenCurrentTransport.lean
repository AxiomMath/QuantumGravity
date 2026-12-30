import QG.Scalar.Integration.Charts.CurrentCovariance
import QG.Scalar.Integration.Charts.FrozenLagrangeConservation

/-! Transport of the frozen spacetime rate, including the original marked-time velocity. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (jacobian pullMetric pullMetric_eq)
open private frozenMetric_smoothAt frozenScalar_smoothAt
  from QG.Scalar.Integration.Charts.FrozenMarkedDevelopment
open private parameterRate_smooth from QG.Scalar.Integration.Charts.HomogeneousSliceCurrent
open private current_germ from QG.Scalar.Integration.Charts.CurrentCovariance

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four}

/-- The untranslated rate is smooth and symmetric on the original solution domain. -/
theorem originalRate_regular (F : ConstrainedFamily c Z u old new p) :
    let V := developmentParameterRate F.developments
    (∀ i j, ContDiffOn ℝ ∞ (fun q => V.1 q i j) old) ∧
      ContDiffOn ℝ ∞ V.2 old ∧ ∀ q ∈ old, (V.1 q).IsSymm := by
  let V := developmentParameterRate F.developments
  let O := F.domain ×ˢ old
  have hO : IsOpen O := F.domainOpen.prod (ProperGauge.baseOverlap F).oldOpen
  have hBase : MapsTo (fun q : Four => ((0 : ℝ), q)) old O := fun _ hq => ⟨F.zero_mem, hq⟩
  refine ⟨fun i j => parameterRate_smooth hO (contDiffOn_infty.mpr (F.metricSmooth i j)) hBase,
    parameterRate_smooth hO (contDiffOn_infty.mpr F.scalarSmooth) hBase, ?_⟩
  intro q hq
  have h (a : ℝ) (ha : a ∈ F.domain) := ((F.overlap a ha).2.original.signature q hq).1
  apply Matrix.ext
  intro i j
  have hn : ∀ᶠ a in 𝓝 (0 : ℝ), a ∈ F.domain := F.domainOpen.mem_nhds F.zero_mem
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hn] with a ha
  exact (h a ha).apply i j

private theorem frozenMarkLine_deriv (F : ConstrainedFamily c Z u old new p) (q : Four) :
    HasDerivAt (fun a => (a,originalMarkTranslation F a q))
      (1,deriv (fun a => (F.marks a).1) 0,0) 0 := by
  have h := ((F.markSmooth 1).contDiffAt (F.domainOpen.mem_nhds F.zero_mem)).fst.differentiableAt_one
  exact (hasDerivAt_id' (0 : ℝ)).prodMk
    (((h.hasDerivAt.sub_const p.1).const_add q.1).prodMk (hasDerivAt_const 0 q.2))

private theorem frozenMarkRate (F : ConstrainedFamily c Z u old new p) {f : ℝ × Four → ℝ}
    {q : Four} (hf : DifferentiableAt ℝ f (0,q)) :
    deriv (fun a => f (a,originalMarkTranslation F a q)) 0 =
      deriv (fun a => f (a,q)) 0 +
      deriv (fun a => (F.marks a).1) 0 * d4 (fun y => f (0,y)) 0 q := by
  let m := deriv (fun a => (F.marks a).1) 0
  let L := fderiv ℝ f (0,q)
  have hAt : ((0 : ℝ),originalMarkTranslation F 0 q) = (0,q) := by simp
  have hOuter : HasFDerivAt f L (0,originalMarkTranslation F 0 q) := by
    rw [hAt]
    exact hf.hasFDerivAt
  have h₁ := hOuter.comp_hasDerivAt 0 (frozenMarkLine_deriv F q)
  have h₀ := hf.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 q))
  have hSec : HasFDerivAt (fun y : Four => ((0 : ℝ),y))
      ((0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Four)) q :=
    (hasFDerivAt_const (0 : ℝ) q).prodMk (hasFDerivAt_id q)
  have h₁' : deriv (fun a => f (a,originalMarkTranslation F a q)) 0 = L (1,m,0) := h₁.deriv
  have h₀' : deriv (fun a => f (a,q)) 0 = L (1,0) := h₀.deriv
  rw [h₁', h₀']
  change L (1,m,0) = L (1,0) + m * d4 (f ∘ fun y : Four => ((0 : ℝ),y)) 0 q
  rw [d4, fderiv_comp q hf hSec.differentiableAt, hSec.fderiv]
  have hSplit : ((1 : ℝ),m,0) = ((1 : ℝ),(0 : Four)) + m • ((0 : ℝ),unit4 0) := by
    simp [unit4]
  rw [hSplit, map_add, map_smul]
  rfl

/-- Freezing the chart commutes with the original field derivative. The
remaining term is the coordinate-time derivative multiplied by the actual
speed of the original mark. -/
theorem frozenMarkedRate_eq_pull_add_time (F : ConstrainedFamily c Z u old new p)
    {q : Four} (hq : q ∈ new) :
    let V := developmentParameterRate F.developments
    let U := developmentParameterRate (frozenMarkedDevelopment F)
    let K := pullback u Z
    let m := deriv (fun a => (F.marks a).1) 0
    (∀ i j, U.1 q i j = pullMetric u V.1 q i j +
      m * d4 (fun y => K.1 y i j) 0 q) ∧
      U.2 q = V.2 (u q) + m * d4 K.2 0 q := by
  intro V U K m
  have hO := ProperGauge.baseOverlap F
  have hQ := hO.maps hq
  have hn := (F.domainOpen.prod hO.oldOpen).mem_nhds
    (show ((0 : ℝ),u q) ∈ F.domain ×ˢ old from ⟨F.zero_mem,hQ⟩)
  have hRates (i j : Index) :
      HasDerivAt (fun a => (F.developments a).1 (u q) i j) (V.1 (u q) i j) 0 := by
    have h := ((F.metricSmooth i j 1).contDiffAt hn).comp 0
      (contDiffAt_id.prodMk (contDiffAt_const (c := u q)))
    exact h.differentiableAt_one.hasDerivAt
  refine ⟨fun i j => ?_, ?_⟩
  · let f := fun z : ℝ × Four => (pullback u (F.developments z.1)).1 z.2 i j
    have hf := (frozenMetric_smoothAt (F := F) (z := (0,q)) F.zero_mem hq 1 i j).differentiableAt_one
    have h := frozenMarkRate F (f := f) hf
    have hPull : deriv (fun a => f (a,q)) 0 = pullMetric u V.1 q i j := by
      have hd : HasDerivAt (fun a => f (a,q)) ((pullback u V).1 q i j) 0 := by
        simp only [f, pullback, Matrix.of_apply, metricPair]
        exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
          ((hRates k l).mul_const _).mul_const _
      rw [pullMetric_eq]; exact hd.deriv
    rw [hPull] at h
    simpa only [f, F.base.1, U, K, m, developmentParameterRate,
      frozenMarkedDevelopment, Matrix.of_apply, Function.comp_apply] using h
  · let f := fun z : ℝ × Four => (pullback u (F.developments z.1)).2 z.2
    have hf := (frozenScalar_smoothAt (F := F) (z := (0,q)) F.zero_mem hq 1).differentiableAt_one
    simpa only [f, F.base.1, U, V, K, m, developmentParameterRate,
      frozenMarkedDevelopment, pullback, Function.comp_def] using frozenMarkRate F (f := f) hf

/-- The two untranslated rates give one conserved spacetime density on
their common original solution patch. -/
theorem originalCurrent_conserved {old' new' : Set Four}
    (F : ConstrainedFamily c Z u old new p) (T : ConstrainedFamily c Z u old' new' p) :
    let V := developmentParameterRate F.developments
    let W := developmentParameterRate T.developments
    let J := einsteinScalarLagrangeCurrent c Z.1 Z.2 V W
    (∀ a, ContDiffOn ℝ ∞ (J a) (old ∩ old')) ∧
      ∀ q ∈ old ∩ old', (∑ a, d4 (J a) a q) = 0 := by
  intro V W J
  have hF := ProperGauge.baseOverlap F
  have hT := ProperGauge.baseOverlap T
  have hO := hF.oldOpen.inter hT.oldOpen
  have hg (i j : Index) : ContDiffOn ℝ ∞ (fun q => Z.1 q i j) (old ∩ old') :=
    contDiffOn_infty.mpr fun n => (hF.original.metric i j n).mono inter_subset_left
  have hφ : ContDiffOn ℝ ∞ Z.2 (old ∩ old') :=
    contDiffOn_infty.mpr fun n => (hF.original.scalar n).mono inter_subset_left
  have hSig (q : Four) (hq : q ∈ old ∩ old') := hF.original.signature q hq.1
  obtain ⟨hV, hVφ, hVs⟩ := originalRate_regular F
  obtain ⟨hW, hWφ, hWs⟩ := originalRate_regular T
  have hVg (i j : Index) : ContDiffOn ℝ ∞ (fun q => V.1 q i j) (old ∩ old') :=
    (hV i j).mono inter_subset_left
  have hWg (i j : Index) : ContDiffOn ℝ ∞ (fun q => W.1 q i j) (old ∩ old') :=
    (hW i j).mono inter_subset_right
  have hVφ' : ContDiffOn ℝ ∞ V.2 (old ∩ old') := hVφ.mono inter_subset_left
  have hWφ' : ContDiffOn ℝ ∞ W.2 (old ∩ old') := hWφ.mono inter_subset_right
  refine ⟨fun a => einsteinScalarLagrangeCurrent_smooth hO hg
    (fun q hq => (hSig q hq).2.2) hφ hVg hVφ' hWg hWφ' a, ?_⟩
  intro q hq
  have hHom {O S : Set Four} (A : ConstrainedFamily c Z u O S p) (hx : q ∈ O) :
      let U := developmentParameterRate A.developments
      (covariantEulerVariation c Z.1 Z.2 U).1 q = 0 ∧
        (covariantEulerVariation c Z.1 Z.2 U).2 q = 0 := by
    have hOpen := A.domainOpen.prod (ProperGauge.baseOverlap A).oldOpen
    have h := covariantEulerVariation_developmentParameterRate (c := c)
      (A := A.developments) hOpen
      (fun i j => contDiffOn_infty.mpr (A.metricSmooth i j))
      (contDiffOn_infty.mpr A.scalarSmooth)
      (fun z hz => ((A.overlap z.1 hz.1).2.original.signature z.2 hz.2).2.2.ne)
      (fun z hz => (A.overlap z.1 hz.1).2.constrained z.2 hz.2)
      (show ((0 : ℝ),q) ∈ A.domain ×ˢ O from ⟨A.zero_mem,hx⟩)
    simpa only [A.base.1] using h
  have hE := einsteinScalar_euler_lagrange_at_solution (c := c) hO hg
    (fun z hz => (hSig z hz).1) (fun z hz => (hSig z hz).2.2) hφ
    hVg hVφ' (fun z hz => hVs z hz.1) hWg hWφ' (fun z hz => hWs z hz.2)
    hq (hF.constrained q hq.1)
  have hEv := hHom F hq.1
  have hEw := hHom T hq.2
  simpa [reciprocityPairDensity, contract, hEv.1, hEv.2, hEw.1, hEw.2, J, V, W] using hE.symm

/-- When the two original mark times have zero first variation, the two
frozen homogeneous directions transport one and the same original current.
The Jacobian is taken in the central chart at the point in question. -/
theorem frozenMarkedCurrent_eq_pull_of_zero_mark_rates {old' new' : Set Four}
    (F : ConstrainedFamily c Z u old new p) (T : ConstrainedFamily c Z u old' new' p)
    (hF0 : deriv (fun a => (F.marks a).1) 0 = 0)
    (hT0 : deriv (fun a => (T.marks a).1) 0 = 0)
    {q : Four} (hq : q ∈ new ∩ new') (hJ : 0 < (jacobian u q).det) :
    let K := pullback u Z
    let U := developmentParameterRate (frozenMarkedDevelopment F)
    let V := developmentParameterRate (frozenMarkedDevelopment T)
    let U₀ := developmentParameterRate F.developments
    let V₀ := developmentParameterRate T.developments
    (fun i => einsteinScalarLagrangeCurrent c K.1 K.2 U V i q) =
      (jacobian u q).det • ((jacobian u q)⁻¹ *ᵥ
        (fun i => einsteinScalarLagrangeCurrent c Z.1 Z.2 U₀ V₀ i (u q))) := by
  intro K U V U₀ V₀
  have hF := ProperGauge.baseOverlap F
  have hT := ProperGauge.baseOverlap T
  have hOpen := hF.newOpen.inter hT.newOpen
  have hOrig := hF.oldOpen.inter hT.oldOpen
  have hSmooth := (F.overlap 0 F.zero_mem).1.toSmoothChange
  rw [F.base.2.1] at hSmooth
  have hG : K.1 =ᶠ[𝓝 q] pullMetric u Z.1 :=
    Eventually.of_forall fun y => (pullMetric_eq u Z.1 y).symm
  have hU : U.1 =ᶠ[𝓝 q] pullMetric u U₀.1 ∧ U.2 =ᶠ[𝓝 q] U₀.2 ∘ u := by
    have hn := hF.newOpen.mem_nhds hq.1
    constructor
    · filter_upwards [hn] with y hy
      ext i j
      simpa only [hF0, zero_mul, add_zero] using (frozenMarkedRate_eq_pull_add_time F hy).1 i j
    · filter_upwards [hn] with y hy
      change U.2 y = U₀.2 (u y)
      simpa only [hF0, zero_mul, add_zero] using (frozenMarkedRate_eq_pull_add_time F hy).2
  have hV : V.1 =ᶠ[𝓝 q] pullMetric u V₀.1 ∧ V.2 =ᶠ[𝓝 q] V₀.2 ∘ u := by
    have hn := hT.newOpen.mem_nhds hq.2
    constructor
    · filter_upwards [hn] with y hy
      ext i j
      simpa only [hT0, zero_mul, add_zero] using (frozenMarkedRate_eq_pull_add_time T hy).1 i j
    · filter_upwards [hn] with y hy
      change V.2 y = V₀.2 (u y)
      simpa only [hT0, zero_mul, add_zero] using (frozenMarkedRate_eq_pull_add_time T hy).2
  obtain ⟨hU₀, hUφ, hUs⟩ := originalRate_regular F
  obtain ⟨hV₀, hVφ, hVs⟩ := originalRate_regular T
  refine (current_germ hG EventuallyEq.rfl hU hV).trans
    (einsteinScalarLagrangeCurrent_pullMetric_on c hOpen hOrig hq ⟨hF.maps hq.1,hT.maps hq.2⟩
      ((hSmooth.smooth 2).mono fun _ hz => hF.newSubset hz.1)
      ⟨fun i j n => (hF.original.metric i j n).mono inter_subset_left,
        fun n => (hF.original.scalar n).mono inter_subset_left, fun y hy => hF.original.signature y hy.1⟩
      (fun i j => (hU₀ i j).mono inter_subset_left) (fun i j => (hV₀ i j).mono inter_subset_right)
      (hUφ.mono inter_subset_left) (hVφ.mono inter_subset_right)
      (fun y hy => hUs y hy.1) (fun y hy => hVs y hy.2) hJ)

end QG.Scalar.Integration
