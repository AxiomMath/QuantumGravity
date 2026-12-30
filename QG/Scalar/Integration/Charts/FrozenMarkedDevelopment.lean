import QG.Scalar.Integration.Charts.HomogeneousSliceCurrent
import QG.Scalar.Integration.Charts.ProperFrozenTransverse
import QG.Scalar.Integration.Charts.Proper
import QG.Scalar.Geometry.Spacetime.IsometryConnection

/-! Spacetime directions for the frozen transverse curves with their
varying original mark times. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply jacobian pullMetric pullMetric_eq)
open private chart_jacobian fieldEq_germ from QG.Scalar.Integration.Charts.Proper

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four}

/-- Translate coordinate time by the actual change in the original mark. -/
def originalMarkTranslation (F : ConstrainedFamily c Z u old new p) (a : ℝ) (q : Four) : Four :=
  (q.1 + ((F.marks a).1 - p.1), q.2)

@[simp] theorem originalMarkTranslation_zero (F : ConstrainedFamily c Z u old new p) :
    originalMarkTranslation F 0 = id := by
  funext q
  simp [originalMarkTranslation, F.base.2.2]

private theorem originalMarkTranslation_derivative (F : ConstrainedFamily c Z u old new p)
    (a : ℝ) (q : Four) :
    HasFDerivAt (originalMarkTranslation F a) (ContinuousLinearMap.id ℝ Four) q := by
  have h : originalMarkTranslation F a = fun y : Four => y + ((F.marks a).1 - p.1, 0) := by
    funext y
    exact Prod.ext rfl (add_zero _).symm
  rw [h]
  exact (hasFDerivAt_id q).add_const _

/-- Freeze the central chart and use the true original time of each
transverse variation. The translation leaves the coordinate columns fixed. -/
def frozenMarkedDevelopment (F : ConstrainedFamily c Z u old new p) (a : ℝ) : Development :=
  let K := pullback u (F.developments a)
  (K.1 ∘ originalMarkTranslation F a, K.2 ∘ originalMarkTranslation F a)

@[simp] theorem frozenMarkedDevelopment_zero (F : ConstrainedFamily c Z u old new p) :
    frozenMarkedDevelopment F 0 = pullback u Z := by
  simp [frozenMarkedDevelopment, F.base.1]


private theorem d4_markTranslation (F : ConstrainedFamily c Z u old new p)
    (a : ℝ) (f : Function4) (i : Index) (q : Four) :
    d4 (f ∘ originalMarkTranslation F a) i q = d4 f i (originalMarkTranslation F a q) := by
  have h : originalMarkTranslation F a = fun y : Four => y + ((F.marks a).1 - p.1, 0) := by
    funext y
    exact Prod.ext rfl (add_zero _).symm
  simp only [h, d4, Function.comp_def, fderiv_comp_add_right]

/-- Restricting the translated frozen development at the central time
recovers the original time of the transverse line in all four ADM slots. -/
theorem frozenMarkedDevelopment_slice (F : ConstrainedFamily c Z u old new p) (a : ℝ) :
    sliceData c (frozenMarkedDevelopment F a) p.1 =
      sliceData c (pullback u (F.developments a)) (F.marks a).1 := by
  let K := pullback u (F.developments a)
  let τ := originalMarkTranslation F a
  have ht (r : Space3) : τ (p.1,r) = ((F.marks a).1,r) := by
    change (p.1 + ((F.marks a).1 - p.1),r) = _
    exact Prod.ext (by ring) rfl
  have hK (q : Four) : Kslice (K.1 ∘ τ) q = Kslice K.1 (τ q) := by
    ext i j
    simp only [Kslice, Matrix.of_apply, Function.comp_apply]
    have hG (i j : Index) (k : Index) :
        d4 (fun x => (K.1 ∘ τ) x i j) k q = d4 (fun x => K.1 x i j) k (τ q) :=
      d4_markTranslation F a (fun x => K.1 x i j) k q
    have hV (i k : Axis) :
        d4 (fun x => shiftOf ((K.1 ∘ τ) x) i) k.succ q =
          d4 (fun x => shiftOf (K.1 x) i) k.succ (τ q) :=
      d4_markTranslation F a (fun x => shiftOf (K.1 x) i) k.succ q
    rw [show d4 (fun x => K.1 (τ x) i.succ j.succ) 0 q =
      d4 (fun x => K.1 x i.succ j.succ) 0 (τ q) from hG _ _ _]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    rw [show d4 (fun x => K.1 (τ x) i.succ j.succ) k.succ q =
      d4 (fun x => K.1 x i.succ j.succ) k.succ (τ q) from hG _ _ _,
      show d4 (fun x => shiftOf (K.1 (τ x)) k) i.succ q =
      d4 (fun x => shiftOf (K.1 x) k) i.succ (τ q) from hV _ _,
      show d4 (fun x => shiftOf (K.1 (τ x)) k) j.succ q =
      d4 (fun x => shiftOf (K.1 x) k) j.succ (τ q) from hV _ _]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext r
    change spatialBlock (K.1 (τ (p.1,r))) = _
    rw [ht]; rfl
  · funext r
    change densitized c (K.1 ∘ τ) (p.1,r) = densitized c K.1 ((F.marks a).1,r)
    have hp : densitized c (K.1 ∘ τ) (p.1,r) = densitized c K.1 (τ (p.1,r)) := by
      simp only [densitized, Function.comp_apply, hK]
    exact hp.trans (congrArg (densitized c K.1) (ht r))
  · funext r
    exact congrArg K.2 (ht r)
  · funext r
    change scalarPi (K.1 ∘ τ, K.2 ∘ τ) (p.1,r) = scalarPi K ((F.marks a).1,r)
    have hp : scalarPi (K.1 ∘ τ, K.2 ∘ τ) (p.1,r) = scalarPi K (τ (p.1,r)) := by
      simp only [scalarPi, Function.comp_apply, show ∀ i, d4 (K.2 ∘ τ) i (p.1,r) =
        d4 K.2 i (τ (p.1,r)) from fun i => d4_markTranslation F a K.2 i (p.1,r)]
    exact hp.trans (congrArg (scalarPi K) (ht r))

private theorem translatedFrozen_eq_pull {F : ConstrainedFamily c Z u old new p}
    (a : ℝ) {q : Four} (hq : originalMarkTranslation F a q ∈ new) :
    (frozenMarkedDevelopment F a).1 q =
      pullMetric ((u : Four → Four) ∘ originalMarkTranslation F a) (F.developments a).1 q := by
  have ho := ProperGauge.baseOverlap F
  have hU : SmoothChange u := by
    simpa only [F.base.2.1] using (F.overlap 0 F.zero_mem).1.toSmoothChange
  have hd := ((hU.smooth 1).contDiffAt
    (u.open_source.mem_nhds (ho.newSubset hq))).differentiableAt_one
  rw [pullMetric_eq, fderiv_comp q hd (originalMarkTranslation_derivative F a q).differentiableAt,
    (originalMarkTranslation_derivative F a q).fderiv, ContinuousLinearMap.comp_id]
  rfl

private theorem frozenMetric_smoothAt {F : ConstrainedFamily c Z u old new p}
    {z : ℝ × Four} (hd : z.1 ∈ F.domain) (hz : z.2 ∈ new)
    (n : ℕ) (i j : Index) :
    ContDiffAt ℝ n (fun a : ℝ × Four => (pullback u (F.developments a.1)).1 a.2 i j) z := by
  have ho := ProperGauge.baseOverlap F
  have hU : SmoothChange u := by
    simpa only [F.base.2.1] using (F.overlap 0 F.zero_mem).1.toSmoothChange
  have hu (n : ℕ) : ContDiffAt ℝ n (u : Four → Four) z.2 :=
    (hU.smooth n).contDiffAt (u.open_source.mem_nhds (ho.newSubset hz))
  have hg (k l : Index) : ContDiffAt ℝ n
      (fun a : ℝ × Four => (F.developments a.1).1 a.2 k l) (z.1, u z.2) :=
    (F.metricSmooth k l n).contDiffAt ((F.domainOpen.prod ho.oldOpen).mem_nhds
      (show (z.1, u z.2) ∈ F.domain ×ˢ old from ⟨hd, ho.maps hz⟩))
  have hD (k l : Index) : ContDiffAt ℝ n
      (fun q : ℝ × Four => coordinate k (fderiv ℝ u q.2 (unit4 l))) z := by
    have hN : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) (u : Four → Four) z.2 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hu (n + 1)
    exact ((coordinate k).contDiff.contDiffAt.comp z.2
      ((hN.fderiv_right le_rfl).clm_apply (g := fun _ => unit4 l) contDiffAt_const)).comp z
        contDiffAt_snd
  simp only [pullback, Matrix.of_apply, metricPair, ← coordinate_apply]
  refine ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => ?_
  have hMap : ContDiffAt ℝ n (fun x : ℝ × Four => (x.1, u x.2)) z :=
    contDiffAt_fst.prodMk ((hu n).comp z contDiffAt_snd)
  have hEntry := (hg k l).comp z hMap
  exact (hEntry.mul (hD k i)).mul (hD l j)

private theorem frozenScalar_smoothAt {F : ConstrainedFamily c Z u old new p}
    {z : ℝ × Four} (hd : z.1 ∈ F.domain) (hz : z.2 ∈ new) (n : ℕ) :
    ContDiffAt ℝ n (fun a : ℝ × Four => (pullback u (F.developments a.1)).2 a.2) z := by
  have ho := ProperGauge.baseOverlap F
  have hU : SmoothChange u := by
    simpa only [F.base.2.1] using (F.overlap 0 F.zero_mem).1.toSmoothChange
  have hu := (hU.smooth n).contDiffAt (u.open_source.mem_nhds (ho.newSubset hz))
  have hφ := (F.scalarSmooth n).contDiffAt ((F.domainOpen.prod ho.oldOpen).mem_nhds
    (show (z.1, u z.2) ∈ F.domain ×ˢ old from ⟨hd, ho.maps hz⟩))
  exact hφ.comp z (contDiffAt_fst.prodMk (hu.comp z contDiffAt_snd))

/-- The actual frozen marked line solves the Einstein–scalar equations on
an open parameter–spacetime neighborhood of the central chart. -/
theorem frozenMarkedDevelopment_regularFamily (F : ConstrainedFamily c Z u old new p) :
    let A := frozenMarkedDevelopment F
    ∃ O : Set (ℝ × Four), IsOpen O ∧ MapsTo (fun q : Four => ((0 : ℝ),q)) new O ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun z : ℝ × Four => (A z.1).1 z.2 i j) O) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Four => (A z.1).2 z.2) O ∧
      (∀ z ∈ O, ((A z.1).1 z.2).IsSymm) ∧
      (∀ z ∈ O, ((A z.1).1 z.2).det ≠ 0) ∧
      ∀ z ∈ O, fieldEq c (A z.1).1 (A z.1).2 z.2 = 0 := by
  let A := frozenMarkedDevelopment F
  let L (a : ℝ) := originalMarkTranslation F a
  let Y (z : ℝ × Four) := L z.1 z.2
  let O := (F.domain ×ˢ (univ : Set Four)) ∩ Y ⁻¹' new
  have ho := ProperGauge.baseOverlap F
  have hU : SmoothChange u := by
    simpa only [F.base.2.1] using (F.overlap 0 F.zero_mem).1.toSmoothChange
  have hY {z : ℝ × Four} (hd : z.1 ∈ F.domain) (n : ℕ) : ContDiffAt ℝ n Y z := by
    have hMark := (F.markSmooth n).contDiffAt (F.domainOpen.mem_nhds hd)
    exact (contDiffAt_snd.fst.add (((hMark.fst.comp z contDiffAt_fst).sub contDiffAt_const))).prodMk
      contDiffAt_snd.snd
  have hYc : ContinuousOn Y (F.domain ×ˢ (univ : Set Four)) :=
    fun _ hz => (hY hz.1 0).continuousAt.continuousWithinAt
  have hO : IsOpen O :=
    hYc.isOpen_inter_preimage (F.domainOpen.prod isOpen_univ) ho.newOpen
  have hBase : MapsTo (fun q : Four => ((0 : ℝ),q)) new O :=
    fun q hq => ⟨⟨F.zero_mem, mem_univ _⟩, by simpa [Y, L] using hq⟩
  have hSym (z : ℝ × Four) (hz : z ∈ O) : ((A z.1).1 z.2).IsSymm := by
    have hg := ((F.overlap z.1 hz.1.1).2.original.signature _ (ho.maps hz.2)).1
    change ((pullback u (F.developments z.1)).1 (Y z)).IsSymm
    rw [show (pullback u (F.developments z.1)).1 (Y z) =
      pullMetric u (F.developments z.1).1 (Y z) from (pullMetric_eq _ _ _).symm, pullMetric]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, hg.eq, mul_assoc]
  have hDet (z : ℝ × Four) (hz : z ∈ O) : ((A z.1).1 z.2).det ≠ 0 := by
    have hJ := chart_jacobian hU (ho.newSubset hz.2)
    have hg := ((F.overlap z.1 hz.1.1).2.original.signature _ (ho.maps hz.2)).2.2
    change ((pullback u (F.developments z.1)).1 (Y z)).det ≠ 0
    have hP : (pullback u (F.developments z.1)).1 (Y z) =
        pullMetric u (F.developments z.1).1 (Y z) :=
      (pullMetric_eq u (F.developments z.1).1 (Y z)).symm
    rw [hP, pullMetric, det_mul, det_mul, det_transpose]
    exact (mul_ne_zero (mul_ne_zero hJ.ne_zero hg.ne) hJ.ne_zero)
  have hEq (z : ℝ × Four) (hz : z ∈ O) : fieldEq c (A z.1).1 (A z.1).2 z.2 = 0 := by
    let a := z.1
    let U := L a ⁻¹' new
    let χ := (u : Four → Four) ∘ L a
    have ha : a ∈ F.domain := hz.1.1
    have hL (n : ℕ) : ContDiff ℝ n (L a) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    have hOpen : IsOpen U := (hL 0).continuous.isOpen_preimage new ho.newOpen
    have hx : z.2 ∈ U := hz.2
    have hχ : ContDiffOn ℝ 3 χ U :=
      (hU.smooth 3).comp (hL 3).contDiffOn fun _ hx' => ho.newSubset hx'
    have hJ : IsUnit (jacobian χ z.2).det := by
      have hd := ((hU.smooth 1).contDiffAt
        (u.open_source.mem_nhds (ho.newSubset hx))).differentiableAt_one
      unfold jacobian χ
      rw [fderiv_comp z.2 hd (originalMarkTranslation_derivative F a z.2).differentiableAt,
        (originalMarkTranslation_derivative F a z.2).fderiv, ContinuousLinearMap.comp_id]
      exact chart_jacobian hU (ho.newSubset hx)
    have hOrig := (F.overlap a ha).2
    have hm : χ z.2 ∈ old := ho.maps hx
    have hMetric : ContDiffOn ℝ 2 (F.developments a).1 old := by
      intro y hy
      exact (QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mpr fun i j =>
        (hOrig.original.metric i j 2).contDiffAt (ho.oldOpen.mem_nhds hy)).contDiffWithinAt
    have hCov := QG.Scalar.Geometry.fieldEq_pullback_on hOpen ho.oldOpen hx hm hχ
      hMetric (hOrig.original.scalar 2) (fun y hy => (hOrig.original.signature y hy).1.eq)
      hJ (isUnit_iff_ne_zero.mpr (hOrig.original.signature _ hm).2.2.ne)
      (hOrig.constrained _ hm)
    have hG : (A a).1 =ᶠ[𝓝 z.2] pullMetric χ (F.developments a).1 := by
      have hn : ∀ᶠ y in 𝓝 z.2, y ∈ U := hOpen.mem_nhds hx
      exact hn.mono fun _ hy => translatedFrozen_eq_pull a hy
    rw [fieldEq_germ c hG (EventuallyEq.rfl : (A a).2 =ᶠ[𝓝 z.2] (F.developments a).2 ∘ χ)]
    exact hCov
  refine ⟨O, hO, hBase, fun i j => ?_, ?_, hSym, hDet, hEq⟩
  · exact contDiffOn_infty.mpr fun n z hz => by
      have h := (frozenMetric_smoothAt (F := F) (z := (z.1, Y z)) hz.1.1 hz.2 n i j).comp z
        (contDiffAt_fst.prodMk (hY hz.1.1 n))
      exact h.contDiffWithinAt
  · exact contDiffOn_infty.mpr fun n z hz => by
      have h := (frozenScalar_smoothAt (F := F) (z := (z.1, Y z)) hz.1.1 hz.2 n).comp z
        (contDiffAt_fst.prodMk (hY hz.1.1 n))
      exact h.contDiffWithinAt

/-- The translated frozen line is homogeneous for the actual linearized
Einstein–scalar equation in the central chart. -/
theorem frozenMarkedDevelopment_homogeneous
    (F : ConstrainedFamily c Z u old new p) {q : Four} (hq : q ∈ new) :
    let K := pullback u Z
    let V := developmentParameterRate (frozenMarkedDevelopment F)
    (covariantEulerVariation c K.1 K.2 V).1 q = 0 ∧
    (covariantEulerVariation c K.1 K.2 V).2 q = 0 := by
  obtain ⟨O, hO, hBase, hg, hφ, _, hDet, hEq⟩ := frozenMarkedDevelopment_regularFamily F
  have hRate := covariantEulerVariation_developmentParameterRate (c := c) hO hg hφ hDet hEq (hBase hq)
  simpa only [frozenMarkedDevelopment_zero] using hRate

end QG.Scalar.Integration
