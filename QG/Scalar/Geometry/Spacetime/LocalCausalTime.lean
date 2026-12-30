import QG.Scalar.Geometry.Spacetime.ClosedMarkedComposition
import QG.Scalar.Geometry.Spacetime.CausalSeedPaths

/-! Causally convex neighborhoods from the uniform coordinate speed bound. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

/-- Every intermediate point of an ordinary causal route between points of
the set stays in the set. -/
def CausallyConvexIn (A : Wait) (W : Set Four) : Prop :=
  ∀ ⦃x y z : Four⦄, x ∈ W → y ∈ W →
    Reaches A.metric A.times x z → Reaches A.metric A.times z y → z ∈ W

/-- The two linear-sided coordinate cones give causally convex neighborhoods
inside any prescribed neighborhood, using only the causal speed bound. -/
theorem exists_causally_convex_neighborhood {A : Wait} {C : ℝ}
    (hC : 0 < C) (hSpeed : CausalSpeedBound A C) {p : Four}
    {N : Set Four} (hN : N ∈ 𝓝 p) :
    ∃ W : Set Four, IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧ CausallyConvexIn A W := by
  obtain ⟨ε,hε,hεN⟩ := Metric.mem_nhds_iff.mp hN
  let r := min ε (C*ε) / 2
  have hr : 0 < r := half_pos (lt_min hε (mul_pos hC hε))
  have hrε : r < ε := (half_lt_self (lt_min hε (mul_pos hC hε))).trans_le (min_le_left _ _)
  have hrC : r < C*ε := (half_lt_self (lt_min hε (mul_pos hC hε))).trans_le (min_le_right _ _)
  let L (q : Four) := dist q.2 p.2 - C*(q.1-p.1)
  let R (q : Four) := dist q.2 p.2 + C*(q.1-p.1)
  let W := {q | L q < r} ∩ {q | R q < r}
  have hLin : Continuous (fun q : Four => C*(q.1-p.1)) :=
    continuous_const.mul (continuous_fst.sub continuous_const)
  have hDist : Continuous (fun q : Four => dist q.2 p.2) := continuous_snd.dist continuous_const
  refine ⟨W,(isOpen_lt (hDist.sub hLin) continuous_const).inter
    (isOpen_lt (hDist.add hLin) continuous_const),?_,?_,?_⟩
  · simpa only [W,L,R,mem_inter_iff,mem_ofPred_eq,dist_self,sub_self,mul_zero,sub_zero,add_zero,and_self] using hr
  · intro q hq
    apply hεN
    have hL : L q < r := hq.1
    have hR : R q < r := hq.2
    have hSpace : dist q.2 p.2 < ε := by
      dsimp [L,R] at hL hR
      linarith only [hL,hR,hrε]
    have hTime : dist q.1 p.1 < ε := by
      rw [Real.dist_eq,abs_lt]
      have hPos := dist_nonneg (x := q.2) (y := p.2)
      dsimp [L,R] at hL hR
      constructor
      · by_contra! h
        have h' := mul_le_mul_of_nonneg_left h hC.le
        linarith only [hL,hPos,h',hrC]
      · by_contra! h
        have h' := mul_le_mul_of_nonneg_left h hC.le
        linarith only [hR,hPos,h',hrC]
    exact mem_ball.mpr (by simpa only [Prod.dist_eq,max_lt_iff] using And.intro hTime hSpace)
  · intro x y z hx hy hxz hzy
    have hFirst := (reaches_of_speed_bound hSpeed hxz).2
    have hLast := (reaches_of_speed_bound hSpeed hzy).2
    have hLeft : L z ≤ L x := by
      have ht := dist_triangle z.2 x.2 p.2
      rw [dist_eq_norm z.2 x.2] at ht
      dsimp [L]
      linarith only [ht,hFirst]
    have hRight : R z ≤ R y := by
      have ht := dist_triangle z.2 y.2 p.2
      rw [dist_comm z.2 y.2,dist_eq_norm y.2 z.2] at ht
      dsimp [R]
      linarith only [ht,hLast]
    exact ⟨hLeft.trans_lt hx.1,hRight.trans_lt hy.2⟩

/-- A nonnegative directional derivative along the causal cones of one
route gives monotonicity along that route. -/
theorem reaches_le_of_fderiv_nonneg {A : Wait} {x y : Four}
    (hxy : Reaches A.metric A.times x y) {f : Four → ℝ}
    (hLocal : ∀ z : Four, Reaches A.metric A.times x z → Reaches A.metric A.times z y →
      DifferentiableAt ℝ f z ∧ ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric z) w w ≤ 0 →
        0 ≤ fderiv ℝ f z w) : f x ≤ f y := by
  induction hxy with
  | refl => exact le_rfl
  | @tail q y hPrefix hPiece ih =>
    apply (ih (fun z hxz hzq => hLocal z hxz (hzq.tail hPiece))).trans
    obtain ⟨u,hu0,hu1,hu,hCone⟩ := hPiece
    rw [← hu0,← hu1]
    have hAt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := by
      have hFirst := Relation.ReflTransGen.single (causalPiece_subinterval hu hCone le_rfl ht.2 ht.1)
      have hLast := Relation.ReflTransGen.single (causalPiece_subinterval hu hCone ht.1 le_rfl ht.2)
      rw [hu0] at hFirst
      rw [hu1] at hLast
      exact hLocal (u t) (hPrefix.trans hFirst) hLast
    have hDer (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (f ∘ u) (fderiv ℝ f (u t) (deriv u t)) t :=
      (hAt t ht).1.hasFDerivAt.comp_hasDerivAt t (hu.differentiable one_ne_zero t).hasDerivAt
    have hMono : MonotoneOn (f ∘ u) (Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hDer t ht).continuousAt.continuousWithinAt)
      · exact fun t ht => (hDer t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hDer t ht').deriv]
        exact (hAt t ht').2 _ (hCone t ht').2.1 (hCone t ht').2.2
    exact hMono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

/-- A signed derivative price on a causally convex neighborhood gives a
strict increase along closed causal reach with distinct endpoint dates. The
positive endpoint is the initial point for an increasing function and the
terminal point for a decreasing one. -/
theorem closed_future_strict_of_gradient {A : Wait} {W : Set Four}
    (hW : IsOpen W) (hConv : CausallyConvexIn A W) {τ : Four → ℝ}
    (hDiff : ∀ p ∈ W, DifferentiableAt ℝ τ p) {sgn : ℝ}
    (hMono : ∀ p ∈ W, ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
      0 ≤ sgn * fderiv ℝ τ p w)
    (hPrice : ∀ η > 0, ∃ k > 0, ∀ p ∈ W, η ≤ τ p →
      ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 → k*w.1 ≤ sgn * fderiv ℝ τ p w)
    {x y : Four} (hx : x ∈ W) (hy : y ∈ W) (hxy : (x,y) ∈ closure (futureReachGraph A))
    (hDate : x.1 < y.1) (hPos : (sgn = 1 ∧ 0 < τ x) ∨ (sgn = -1 ∧ 0 < τ y)) :
    0 < sgn * (τ y-τ x) := by
  obtain ⟨z,hz,hLim⟩ := mem_closure_iff_seq_limit.mp hxy
  obtain ⟨η,hη,hNear⟩ : ∃ η > 0, ∀ᶠ n in atTop,
      (sgn = 1 ∧ η ≤ τ (z n).1) ∨ (sgn = -1 ∧ η ≤ τ (z n).2) := by
    rcases hPos with ⟨hs,hxPos⟩ | ⟨hs,hyPos⟩
    · have he := (((hDiff x hx).continuousAt.tendsto.comp hLim.fst_nhds).eventually
        (isOpen_Ioi.mem_nhds (half_lt_self hxPos)))
      exact ⟨τ x / 2,half_pos hxPos,he.mono (fun _ hn => Or.inl ⟨hs,hn.le⟩)⟩
    · have he := (((hDiff y hy).continuousAt.tendsto.comp hLim.snd_nhds).eventually
        (isOpen_Ioi.mem_nhds (half_lt_self hyPos)))
      exact ⟨τ y / 2,half_pos hyPos,he.mono (fun _ hn => Or.inr ⟨hs,hn.le⟩)⟩
  obtain ⟨k,hk,hGradient⟩ := hPrice η hη
  have hOrder {a b : Four} (ha : a ∈ W) (hb : b ∈ W)
      (hab : Reaches A.metric A.times a b) : sgn * τ a ≤ sgn * τ b := by
    apply reaches_le_of_fderiv_nonneg hab
    intro p hap hpb
    have hp := hConv ha hb hap hpb
    have hd := (hDiff p hp).hasFDerivAt.const_mul sgn
    exact ⟨hd.differentiableAt,fun w hw hc => by
      simpa only [hd.fderiv,smul_apply,smul_eq_mul] using hMono p hp w hw hc⟩
  have hEventually : ∀ᶠ n in atTop,
      k*((z n).2.1-(z n).1.1) ≤ sgn*(τ (z n).2-τ (z n).1) := by
    filter_upwards [hNear,hLim.fst_nhds.eventually (hW.mem_nhds hx),
      hLim.snd_nhds.eventually (hW.mem_nhds hy)] with n hn hnX hnY
    have hScore : sgn*τ (z n).1-k*(z n).1.1 ≤ sgn*τ (z n).2-k*(z n).2.1 := by
      apply reaches_le_of_fderiv_nonneg (f := fun p => sgn*τ p-k*p.1) (hz n : Reaches A.metric A.times (z n).1 (z n).2)
      intro p hpX hpY
      have hp := hConv hnX hnY hpX hpY
      have hpPrice : η ≤ τ p := by
        rcases hn with ⟨hs,hn⟩ | ⟨hs,hn⟩
        · have h := hOrder hnX hp hpX
          exact hn.trans (by simpa only [hs,one_mul] using h)
        · have h := hOrder hp hnY hpY
          rw [hs,neg_one_mul,neg_one_mul,neg_le_neg_iff] at h
          exact hn.trans h
      have hTime := (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt (x := p)
      have hd : HasFDerivAt (fun p : Four => sgn*τ p-k*p.1)
          (sgn • fderiv ℝ τ p - k • ContinuousLinearMap.fst ℝ ℝ Space3) p :=
        ((hDiff p hp).hasFDerivAt.const_mul sgn).sub (hTime.const_mul k)
      refine ⟨hd.differentiableAt,fun w hw hc => ?_⟩
      rw [hd.fderiv]
      change 0 ≤ sgn * fderiv ℝ τ p w - k*w.1
      exact sub_nonneg.mpr (hGradient p hp hpPrice w hw hc)
    linarith only [hScore]
  have hLower := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (hLim.snd_nhds.fst_nhds.sub hLim.fst_nhds.fst_nhds))
    (tendsto_const_nhds.mul (((hDiff y hy).continuousAt.tendsto.comp hLim.snd_nhds).sub
      ((hDiff x hx).continuousAt.tendsto.comp hLim.fst_nhds))) hEventually
  exact (mul_pos hk (sub_pos.mpr hDate)).trans_le hLower

/-- The same price forces a strict increase on every nontrivial closed
predecessor toward the marked slice. -/
theorem closed_marked_strict_of_gradient {A : Wait} {C : ℝ}
    (hC : 0 ≤ C) (hSpeed : CausalSpeedBound A C) {W : Set Four}
    (hW : IsOpen W) (hConv : CausallyConvexIn A W) {τ : Four → ℝ}
    (hDiff : ∀ p ∈ W, DifferentiableAt ℝ τ p) {sgn : ℝ}
    (hMono : ∀ p ∈ W, ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
      0 ≤ sgn * fderiv ℝ τ p w)
    (hPrice : ∀ η > 0, ∃ k > 0, ∀ p ∈ W, η ≤ τ p →
      ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 → k*w.1 ≤ sgn * fderiv ℝ τ p w)
    {q p : Four} (hq : q ∈ W) (hp : p ∈ W) (hpPos : 0 < τ p) (hNe : q ≠ p)
    (hqp : (q,p) ∈ closure (towardsMarkedSliceGraph A))
    (hSide : (sgn = 1 ∧ p.1 < A.time) ∨ (sgn = -1 ∧ A.time < p.1)) : τ p < τ q := by
  have hDate : q.1 ≠ p.1 := by
    intro hEq
    apply hNe
    apply Prod.ext hEq
    apply dist_le_zero.mp
    simpa only [hEq,sub_self,abs_zero,mul_zero] using towardsMarkedSliceGraph_closed_displacement hSpeed hqp
  have hInterval := (towards_marked_slice_closed_speed hC hSpeed hqp).1
  have hRelation := marked_predecessor_closed_future hSpeed hqp
  rcases hSide with ⟨hs,hpBelow⟩ | ⟨hs,hpAbove⟩
  · rw [uIcc_of_ge hpBelow.le] at hInterval
    have h := closed_future_strict_of_gradient hW hConv hDiff hMono hPrice hp hq
      (hRelation.2 hpBelow) (lt_of_le_of_ne hInterval.1 hDate.symm) (Or.inl ⟨hs,hpPos⟩)
    exact sub_pos.mp (by simpa only [hs,one_mul] using h)
  · rw [uIcc_of_le hpAbove.le] at hInterval
    have h := closed_future_strict_of_gradient hW hConv hDiff hMono hPrice hq hp
      (hRelation.1 hpAbove) (lt_of_le_of_ne hInterval.2 hDate) (Or.inr ⟨hs,hpPos⟩)
    exact sub_pos.mp (by simpa only [hs,neg_one_mul,neg_sub] using h)

end QG.Scalar.Geometry
