import QG.Scalar.Integration.Charts.FrozenCurrentTransport
import QG.Scalar.Integration.Charts.ProperMotionRegularity

/-! The difference of the central and original coordinate-time directions. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry.Gauge

set_option autoImplicit false

private def originalTimeVector (u : OpenPartialHomeomorph Four Four) (q : Four) : Four :=
  fderiv ℝ u.symm (u q) (unit4 0)

/-- The central coordinate time vector minus the original time vector
transported to the central chart. -/
def markTimeCorrection (u : OpenPartialHomeomorph Four Four) (q : Four) : Four :=
  unit4 0 - originalTimeVector u q

private theorem derivative_inverse_right {u : OpenPartialHomeomorph Four Four}
    (hu : SmoothChange u) {q : Four} (hq : q ∈ u.source) :
    (fderiv ℝ u q).comp (fderiv ℝ u.symm (u q)) = ContinuousLinearMap.id ℝ Four := by
  have huq := ((hu.smooth 1).contDiffAt (u.open_source.mem_nhds hq)).differentiableAt_one
  have hvq := ((hu.smoothInverse 1).contDiffAt
    (u.open_target.mem_nhds (u.map_source hq))).differentiableAt_one
  have he : (u : Four → Four) ∘ u.symm =ᶠ[𝓝 (u q)] id := by
    filter_upwards [u.open_target.mem_nhds (u.map_source hq)] with x hx
    exact u.right_inv hx
  rw [← fderiv_id (𝕜 := ℝ) (x := u q), ← he.fderiv_eq,
    fderiv_comp (u q) (by simpa only [u.left_inv hq] using huq) hvq, u.left_inv hq]

private theorem originalTimeVector_push {u : OpenPartialHomeomorph Four Four}
    (hu : SmoothChange u) {q : Four} (hq : q ∈ u.source) :
    fderiv ℝ u q (originalTimeVector u q) = unit4 0 :=
  DFunLike.congr_fun (derivative_inverse_right hu hq) (unit4 0)

private theorem originalTimeVector_smooth {u : OpenPartialHomeomorph Four Four}
    (hu : SmoothChange u) (n : ℕ) :
    ContDiffOn ℝ n (originalTimeVector u) u.source := by
  have hV : ContDiffOn ℝ n (fderiv ℝ u.symm) u.target :=
    (hu.smoothInverse (n + 1)).fderiv_of_isOpen u.open_target (by norm_cast)
  have hD := hV.clm_apply (contDiffOn_const (c := unit4 0))
  exact hD.comp (hu.smooth n) fun _ hx => u.map_source hx

theorem markTimeCorrection_smooth {u : OpenPartialHomeomorph Four Four} (hu : SmoothChange u) :
    ContDiffOn ℝ ∞ (markTimeCorrection u) u.source :=
  contDiffOn_infty.mpr fun n => (contDiffOn_const (c := unit4 0)).sub (originalTimeVector_smooth hu n)

private theorem originalTimeVector_diff {u : OpenPartialHomeomorph Four Four}
    (hu : SmoothChange u) {q : Four} (hq : q ∈ u.source) :
    DifferentiableAt ℝ (originalTimeVector u) q := by
  exact ((originalTimeVector_smooth hu 1).contDiffAt
    (u.open_source.mem_nhds hq)).differentiableAt_one

private theorem originalTimeVector_second {u : OpenPartialHomeomorph Four Four}
    (hu : SmoothChange u) {q : Four} (hq : q ∈ u.source) (v : Four) :
    fderiv ℝ (fun x => fderiv ℝ u x v) q (originalTimeVector u q) +
      fderiv ℝ u q (fderiv ℝ (originalTimeVector u) q v) = 0 := by
  let L := fderiv ℝ u
  let Y := originalTimeVector u
  have hU := (hu.smooth 2).contDiffAt (u.open_source.mem_nhds hq)
  have hL := (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hY := originalTimeVector_diff hu hq
  have hSym := hU.isSymmSndFDerivAt (by norm_num)
  have he : (fun x => L x (Y x)) =ᶠ[𝓝 q] fun _ => unit4 0 := by
    filter_upwards [u.open_source.mem_nhds hq] with x hx
    exact originalTimeVector_push hu hx
  have hz : fderiv ℝ (fun x => L x (Y x)) q = 0 :=
    he.fderiv_eq.trans (fderiv_const_apply (unit4 0))
  rw [fderiv_clm_apply hL hY] at hz
  have hzero := congrArg (fun D : Four →L[ℝ] Four => D v) hz
  rw [fderiv_clm_apply hL (differentiableAt_const v)]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_const_apply, _root_.zero_apply, map_zero, zero_add]
    at hzero ⊢
  rw [hSym (Y q) v, add_comm]
  exact hzero

private theorem at4_unit (i j : Index) :
    at4 (unit4 j) i = if i = j then 1 else 0 := by
  have h := congrArg (fun M : Tensor => M i j) matrixOf_id
  simpa only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply] using h

private theorem lie_metricPair {g : Metric4} {Y : Four → Four} {q : Four}
    (hY : DifferentiableAt ℝ Y q) (i j : Index) :
    Null.lie g Y q i j =
      fderiv ℝ (fun x => g x i j) q (Y q) +
        metricPair (g q) (fderiv ℝ Y q (unit4 i)) (unit4 j) +
        metricPair (g q) (unit4 i) (fderiv ℝ Y q (unit4 j)) := by
  have hCoord (a k : Index) : d4 (fun x => at4 (Y x) a) k q =
      at4 (fderiv ℝ Y q (unit4 k)) a := by
    simpa only [Function.comp_def, coordinate_apply, jacobian, matrixOf_apply] using d4_coord hY a k
  rw [linear_expansion (fderiv ℝ (fun x => g x i j) q) (Y q)]
  simp only [Null.lie, Matrix.of_apply, hCoord]
  simp only [smul_eq_mul, d4, metricPair,
    at4_unit, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b : Index => if a = i then g q a b *
    at4 (fderiv ℝ Y q (unit4 j)) b else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem fderiv_sum_apply {ι : Type*} (s : Finset ι) {f : ι → Function4} {q : Four}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) q) (V : Four) :
    fderiv ℝ (fun x => ∑ i ∈ s, f i x) q V = ∑ i ∈ s, fderiv ℝ (f i) q V := by
  simp only [fderiv_fun_sum hf, _root_.sum_apply]

private theorem fderiv_mul_apply {f g : Function4} {q : Four}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (V : Four) :
    fderiv ℝ (fun x => f x * g x) q V =
      fderiv ℝ f q V * g q + f q * fderiv ℝ g q V := by
  simp [fderiv_fun_mul hf hg, mul_comm, add_comm]

private theorem metricPair_derivative {g : Metric4} {v w : Four → Four} {q : Four}
    (hg : ∀ a b, DifferentiableAt ℝ (fun x => g x a b) q)
    (hv : DifferentiableAt ℝ v q) (hw : DifferentiableAt ℝ w q) (V : Four) :
    fderiv ℝ (fun x => metricPair (g x) (v x) (w x)) q V =
      metricPair (Matrix.of fun a b => fderiv ℝ (fun x => g x a b) q V) (v q) (w q) +
        metricPair (g q) (fderiv ℝ v q V) (w q) +
        metricPair (g q) (v q) (fderiv ℝ w q V) := by
  let v₀ (a : Index) : Function4 := coordinate a ∘ v
  let w₀ (b : Index) : Function4 := coordinate b ∘ w
  have hdv (a : Index) : DifferentiableAt ℝ (v₀ a) q := (coordinate a).differentiableAt.comp q hv
  have hdw (b : Index) : DifferentiableAt ℝ (w₀ b) q := (coordinate b).differentiableAt.comp q hw
  have hv₁ (a : Index) : fderiv ℝ (v₀ a) q V = at4 (fderiv ℝ v q V) a := by
    change fderiv ℝ (coordinate a ∘ v) q V = _
    rw [fderiv_comp q (coordinate a).differentiableAt hv, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, coordinate_apply]
  have hw₁ (b : Index) : fderiv ℝ (w₀ b) q V = at4 (fderiv ℝ w q V) b := by
    change fderiv ℝ (coordinate b ∘ w) q V = _
    rw [fderiv_comp q (coordinate b).differentiableAt hw, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, coordinate_apply]
  have hProd (a b : Index) : DifferentiableAt ℝ (fun x => g x a b * v₀ a x * w₀ b x) q :=
    ((hg a b).mul (hdv a)).mul (hdw b)
  have hInner (a : Index) : DifferentiableAt ℝ (fun x => ∑ b, g x a b * v₀ a x * w₀ b x) q :=
    DifferentiableAt.fun_sum fun b _ => hProd a b
  change fderiv ℝ (fun x => ∑ a, ∑ b, g x a b * v₀ a x * w₀ b x) q V = _
  rw [fderiv_sum_apply (f := fun a x => ∑ b, g x a b * v₀ a x * w₀ b x) Finset.univ
    (fun a _ => hInner a)]
  have hRow (a : Index) : fderiv ℝ (fun x => ∑ b, g x a b * v₀ a x * w₀ b x) q V =
      ∑ b, fderiv ℝ (fun x => g x a b * v₀ a x * w₀ b x) q V :=
    fderiv_sum_apply Finset.univ (fun b _ => hProd a b) V
  have hEntry (a b : Index) : fderiv ℝ (fun x => g x a b * v₀ a x * w₀ b x) q V =
      (fderiv ℝ (fun x => g x a b) q V * v₀ a q +
        g q a b * at4 (fderiv ℝ v q V) a) * w₀ b q +
        g q a b * v₀ a q * at4 (fderiv ℝ w q V) b := by
    rw [fderiv_mul_apply (f := fun x => g x a b * v₀ a x) ((hg a b).mul (hdv a)) (hdw b),
      fderiv_mul_apply (f := fun x => g x a b) (hg a b) (hdv a), hv₁, hw₁]
  simp_rw [hRow, hEntry]
  simp only [metricPair, Matrix.of_apply, add_mul, Finset.sum_add_distrib, v₀, w₀,
    Function.comp_apply, coordinate_apply]

private theorem metricPair_neg_left (g : Tensor) (v w : Four) :
    metricPair g (-v) w = -metricPair g v w := by
  simp only [metricPair, ← coordinate_apply, map_neg, mul_neg, neg_mul, Finset.sum_neg_distrib]

private theorem metricPair_neg_right (g : Tensor) (v w : Four) :
    metricPair g v (-w) = -metricPair g v w := by
  simp only [metricPair, ← coordinate_apply, map_neg, mul_neg, Finset.sum_neg_distrib]

/-- The componentwise coordinate-time derivative in a fixed chart. -/
def coordinateTimeRate (Z : Development) : Development :=
  (fun q => Matrix.of fun i j => d4 (fun x => Z.1 x i j) 0 q, d4 Z.2 0)

/-- On the central chart the difference between the central coordinate-time
derivative and the fixed pullback of the original coordinate-time derivative
is the metric and scalar Lie variation along the same vector. -/
theorem coordinateTimeRate_pullback_sub {u : OpenPartialHomeomorph Four Four}
    (hu : SmoothChange u) (Z : Development) {q : Four} (hq : q ∈ u.source)
    (hg : ∀ i j, DifferentiableAt ℝ (fun x => Z.1 x i j) (u q))
    (hφ : DifferentiableAt ℝ Z.2 (u q)) :
    let K := pullback u Z
    (∀ i j, (coordinateTimeRate K).1 q i j -
      (pullback u (coordinateTimeRate Z)).1 q i j = Null.lie K.1 (markTimeCorrection u) q i j) ∧
    (coordinateTimeRate K).2 q - (coordinateTimeRate Z).2 (u q) =
      fderiv ℝ K.2 q (markTimeCorrection u q) := by
  intro K
  let Y := originalTimeVector u
  let X := markTimeCorrection u
  let L := fderiv ℝ u
  have hU := (hu.smooth 2).contDiffAt (u.open_source.mem_nhds hq)
  have hdU := hU.differentiableAt (by norm_num)
  have hdL := (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hdY := originalTimeVector_diff hu hq
  have hdX : DifferentiableAt ℝ X q := (differentiableAt_const _).sub hdY
  have hP : L q (Y q) = unit4 0 := originalTimeVector_push hu hq
  have hDX : fderiv ℝ X q = -fderiv ℝ Y q := fderiv_const_sub (unit4 0)
  have hD (i : Index) :
      fderiv ℝ (fun x => L x (unit4 i)) q (Y q) = -L q (fderiv ℝ Y q (unit4 i)) :=
    eq_neg_of_add_eq_zero_left (originalTimeVector_second hu hq (unit4 i))
  have hComp (g : Function4) (hG : DifferentiableAt ℝ g (u q)) :
      fderiv ℝ (g ∘ u) q (Y q) = d4 g 0 (u q) := by
    rw [fderiv_comp q hG hdU, ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ g (u q)) hP
  have hPushTime (i j : Index) :
      fderiv ℝ (fun x => K.1 x i j) q (Y q) =
        (pullback u (coordinateTimeRate Z)).1 q i j -
        metricPair (K.1 q) (fderiv ℝ Y q (unit4 i)) (unit4 j) -
        metricPair (K.1 q) (unit4 i) (fderiv ℝ Y q (unit4 j)) := by
    change fderiv ℝ (fun x => metricPair (Z.1 (u x)) (L x (unit4 i)) (L x (unit4 j))) q (Y q) = _
    have hField (a b : Index) : DifferentiableAt ℝ (fun x => Z.1 (u x) a b) q :=
      (hg a b).comp q hdU
    have hV (k : Index) : DifferentiableAt ℝ (fun x => L x (unit4 k)) q :=
      hdL.clm_apply (differentiableAt_const _)
    rw [metricPair_derivative hField (hV i) (hV j), hD i, hD j, metricPair_neg_left,
      metricPair_neg_right, metricPair_pullback, metricPair_pullback]
    have ht (a b : Index) : fderiv ℝ (fun x => Z.1 (u x) a b) q (Y q) =
        d4 (fun x => Z.1 x a b) 0 (u q) := hComp _ (hg a b)
    simp only [ht, pullback, coordinateTimeRate, Matrix.of_apply, sub_eq_add_neg, L]
  constructor
  · intro i j
    rw [lie_metricPair hdX, hDX, _root_.neg_apply, _root_.neg_apply, metricPair_neg_left,
      metricPair_neg_right]
    change _ = (fderiv ℝ (fun x => K.1 x i j) q) (unit4 0 - Y q) + _ + _
    rw [map_sub, hPushTime]
    simp only [coordinateTimeRate, Matrix.of_apply, d4]
    ring
  · change d4 K.2 0 q - d4 Z.2 0 (u q) =
      fderiv ℝ K.2 q (unit4 0 - Y q)
    rw [map_sub]
    exact congrArg (fun r => d4 K.2 0 q - r) (hComp Z.2 hφ).symm

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four}

/-- The mark-speed term of the frozen rate splits into a fixed original time
translation and the Lie correction on the actual central chart. -/
theorem frozenMarkedRate_eq_pull_add_lie (F : ConstrainedFamily c Z u old new p)
    {q : Four} (hq : q ∈ new) :
    let V := developmentParameterRate F.developments
    let U := developmentParameterRate (frozenMarkedDevelopment F)
    let K := pullback u Z
    let D := pullback u (coordinateTimeRate Z)
    let X := markTimeCorrection u
    let m := deriv (fun a => (F.marks a).1) 0
    (∀ i j, U.1 q i j = pullMetric u V.1 q i j +
      m * (D.1 q i j + Null.lie K.1 X q i j)) ∧
    U.2 q = V.2 (u q) + m * (D.2 q + fderiv ℝ K.2 q (X q)) := by
  intro V U K D X m
  have hO := ProperGauge.baseOverlap F
  have hu := (F.overlap 0 F.zero_mem).1.toSmoothChange
  rw [F.base.2.1] at hu
  have hp := hO.oldOpen.mem_nhds (hO.maps hq)
  have h := coordinateTimeRate_pullback_sub hu Z (hO.newSubset hq)
    (fun i j => ((hO.original.metric i j 1).contDiffAt hp).differentiableAt_one)
    (((hO.original.scalar 1).contDiffAt hp).differentiableAt_one)
  have hRate := frozenMarkedRate_eq_pull_add_time F hq
  constructor
  · intro i j
    have hm := h.1 i j
    change d4 (fun x => K.1 x i j) 0 q - D.1 q i j = Null.lie K.1 X q i j at hm
    rw [hRate.1, sub_eq_iff_eq_add.mp hm, add_comm (Null.lie K.1 X q i j)]
  · have hs := h.2
    change d4 K.2 0 q - D.2 q = fderiv ℝ K.2 q (X q) at hs
    rw [hRate.2, sub_eq_iff_eq_add.mp hs, add_comm (fderiv ℝ K.2 q (X q))]

open private chartDerivative_tendsto velocity_tendsto_zero_of_chartDerivative
  from QG.Scalar.Integration.Charts.ProperMotionRegularity

/-- The correction tends to zero along the certified marked slice end. -/
theorem markTimeCorrection_tendsto (hEnd : SmoothEnd u (movedMark u p).1)
    (hO : Overlap c Z u old new p) :
    Tendsto (fun r => markTimeCorrection u ((movedMark u p).1, r))
      (cocompact Space3) (𝓝 0) := by
  apply velocity_tendsto_zero_of_chartDerivative (chartDerivative_tendsto hEnd)
  have hDiff := (hEnd.endDerivative (unit4 0)).sub (tendsto_const_nhds (x := unit4 0))
  apply (show Tendsto (fun r => fderiv ℝ u ((movedMark u p).1, r) (unit4 0) - unit4 0)
      (cocompact Space3) (𝓝 0) by simpa only [sub_self] using hDiff).congr'
  filter_upwards [hO.newEnd] with r hr
  change _ = fderiv ℝ u ((movedMark u p).1, r) (markTimeCorrection u ((movedMark u p).1, r))
  rw [markTimeCorrection, map_sub, originalTimeVector_push hEnd.toSmoothChange (hO.newSubset hr)]

end QG.Scalar.Integration
