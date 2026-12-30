import QG.Scalar.BlackHoles.Barriers.RadialWaves.RayChartInverse

/-! Complete scalar characteristics for the exterior transport. -/

noncomputable section

open Set Filter QG.ScalarModel.BH
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

private theorem scalarFlow_lipschitz {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (a b c d : ℝ) : ∃ K : NNReal, LipschitzOnWith K f (Icc a b ×ˢ Icc c d) := by
  let P := Icc a b ×ˢ Icc c d
  have hcont : ContinuousOn (fun p => ‖fderiv ℝ f p‖) P :=
    (hf.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact P).bddAbove_image hcont
  refine ⟨⟨max 0 K, le_max_left _ _⟩,
    ((convex_Icc a b).prod (convex_Icc c d)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun q _ => hf.differentiable (by simp) q) (fun q hq => ?_)⟩
  exact (hK ⟨q,hq,rfl⟩).trans (le_max_right _ _)

private theorem scalarFlow_rect {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (t₀ R : ℝ)
    (hR : 0 < R) (hb : ∃ C : ℝ, ∀ t ∈ Icc (t₀-R) (t₀+R), ∀ y, |f (t,y)| ≤ C) :
    ∃ u : Plane → ℝ, ContinuousOn u (Icc (-R) R ×ˢ Icc (t₀-R) (t₀+R)) ∧
      ∀ s ∈ Icc (-R) R, u (s,t₀) = s ∧
        ∀ t ∈ Ioo (t₀-R) (t₀+R), HasDerivAt (fun z => u (s,z)) (f (t,u (s,t))) t := by
  obtain ⟨C,hC⟩ := hb
  let J := Icc (t₀-R) (t₀+R)
  have ht₀ : t₀ ∈ J := ⟨by linarith, by linarith⟩
  let r : NNReal := ⟨R,hR.le⟩
  let L : NNReal := ⟨C, (abs_nonneg _).trans (hC t₀ ht₀ 0)⟩
  let A := r + L*r
  obtain ⟨K,hK⟩ := scalarFlow_lipschitz hf (t₀-R) (t₀+R) (-A : ℝ) A
  let g (t y : ℝ) := f (t,y)
  have hP : IsPicardLindelof g (⟨t₀,ht₀⟩ : J) 0 A r L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      have hm : MapsTo (fun y : ℝ => (t,y)) (Metric.closedBall 0 A)
          (J ×ˢ Icc (-A : ℝ) A) := by
        intro y hy
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hy
        exact ⟨ht,hy⟩
      have hLip : LipschitzWith 1 (fun y : ℝ => (t,y)) := by
        simpa using (LipschitzWith.const t).prodMk (LipschitzWith.id (α := ℝ))
      simpa only [mul_one,Function.comp_def,g] using hK.comp hLip.lipschitzOnWith hm
    · intro y _
      exact (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    · intro t ht y _
      exact Real.norm_eq_abs _ ▸ hC t ht y
    · change (L : ℝ)*max (t₀+R-t₀) (t₀-(t₀-R)) ≤ (A : ℝ)-r
      rw [show t₀+R-t₀ = R by ring, show t₀-(t₀-R) = R by ring, max_self]
      change (L : ℝ)*R ≤ (R+(L : ℝ)*R)-R
      linarith
  obtain ⟨u,hu,huc⟩ := hP.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr (s : ℝ) : s ∈ Icc (-R) R → s ∈ Metric.closedBall (0:ℝ) r := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact id
  exact ⟨u, huc.mono (fun p hp => ⟨hr _ hp.1,hp.2⟩), fun s hs =>
    ⟨(hu s (hr s hs)).1, fun t ht =>
      ((hu s (hr s hs)).2 t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩⟩

private theorem scalarFlow_agree {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    {v w : ℝ → ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hv : ContinuousOn v (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hvd : ∀ t ∈ Ioo a b, HasDerivAt v (f (t,v t)) t)
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (f (t,w t)) t) (hinit : v t₀ = w t₀) :
    EqOn v w (Icc a b) := by
  let J := Icc a b
  obtain ⟨c,hc⟩ := (isCompact_Icc : IsCompact J).bddAbove_image hv.abs
  obtain ⟨d,hd⟩ := (isCompact_Icc : IsCompact J).bddAbove_image hw.abs
  let R := max c d
  have hV (t : ℝ) (ht : t ∈ J) : v t ∈ Icc (-R) R :=
    abs_le.mp ((hc ⟨t,ht,rfl⟩).trans (le_max_left _ _))
  have hW (t : ℝ) (ht : t ∈ J) : w t ∈ Icc (-R) R :=
    abs_le.mp ((hd ⟨t,ht,rfl⟩).trans (le_max_right _ _))
  obtain ⟨K,hK⟩ := scalarFlow_lipschitz hf a b (-R) R
  apply ODE_solution_unique_of_mem_Icc (K := K) (v := fun t y => f (t,y)) (s := fun _ => Icc (-R) R)
    _ ht₀ hv hvd (fun t ht => hV t ⟨ht.1.le,ht.2.le⟩) hw hwd
    (fun t ht => hW t ⟨ht.1.le,ht.2.le⟩) hinit
  intro t ht
  have hLip : LipschitzWith 1 (fun y : ℝ => (t,y)) := by
    simpa using (LipschitzWith.const t).prodMk (LipschitzWith.id (α := ℝ))
  simpa only [mul_one,Function.comp_def] using hK.comp hLip.lipschitzOnWith
    (show MapsTo (fun y : ℝ => (t,y)) (Icc (-R) R) (J ×ˢ Icc (-R) R) from
      fun y hy => ⟨⟨ht.1.le,ht.2.le⟩,hy⟩)

/-- Smooth scalar ODE solutions on the full line are determined by one
common value, at any initial or terminal time. -/
theorem scalarFlow_unique {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {v w : ℝ → ℝ} {a : ℝ}
    (hv : ∀ t, HasDerivAt v (f (t, v t)) t) (hw : ∀ t, HasDerivAt w (f (t, w t)) t)
    (hinit : v a = w a) : v = w := by
  funext t
  let l := min a t - 1
  let r := max a t + 1
  have ha : a ∈ Ioo l r := ⟨by change min a t - 1 < a; linarith only [min_le_left a t],
    by change a < max a t + 1; linarith only [le_max_left a t]⟩
  have ht : t ∈ Icc l r := ⟨by change min a t - 1 ≤ t; linarith only [min_le_right a t],
    by change t ≤ max a t + 1; linarith only [le_max_right a t]⟩
  exact scalarFlow_agree hf ha (fun s _ => (hv s).continuousAt.continuousWithinAt)
    (fun s _ => (hw s).continuousAt.continuousWithinAt) (fun s _ => hv s) (fun s _ => hw s) hinit ht

/-- A smooth scalar field uniformly bounded in space on each compact time
interval has an actual jointly smooth flow on the whole line. -/
theorem completeScalarFlow {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (t₀ : ℝ)
    (hb : ∀ R > (0 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc (t₀-R) (t₀+R), ∀ y, |f (t,y)| ≤ C) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ (∀ s, u (s,t₀) = s) ∧
      (∀ s t, HasDerivAt (fun z => u (s,z)) (f (t,u (s,t))) t) ∧
      (∀ s t, HasDerivAt (fun r => u (r,t)) (rayLabelRate f u s t t₀) s) := by
  have he (R : ℝ) (hR : 0 < R) := scalarFlow_rect hf t₀ R hR (hb R hR)
  choose U hUc hU using he
  let radius (p : Plane) := |p.1| + |p.2-t₀| + 1
  have hr₀ (p : Plane) : 0 < radius p := by dsimp [radius]; positivity
  let u (p : Plane) := U (radius p) (hr₀ p) p
  have hrad (p : Plane) : p ∈ Ioo (-radius p) (radius p) ×ˢ Ioo (t₀-radius p) (t₀+radius p) :=
    ⟨⟨by linarith only [neg_abs_le p.1, abs_nonneg (p.2-t₀)],
       by linarith only [le_abs_self p.1, abs_nonneg (p.2-t₀)]⟩,
     ⟨by linarith only [neg_abs_le (p.2-t₀), abs_nonneg p.1],
       by linarith only [le_abs_self (p.2-t₀), abs_nonneg p.1]⟩⟩
  have hcompat (R : ℝ) (hR : 0 < R) (p : Plane)
      (hp : p ∈ Ioo (-R) R ×ˢ Ioo (t₀-R) (t₀+R)) : u p = U R hR p := by
    let r := min (radius p) R
    have hr := lt_min (hr₀ p) hR
    have ht₀ : t₀ ∈ Ioo (t₀-r) (t₀+r) := ⟨by linarith, by linarith⟩
    have hs (A : ℝ) (hA : r ≤ A) : Icc (-r) r ⊆ Icc (-A) A :=
      Icc_subset_Icc (neg_le_neg hA) hA
    have hJ (A : ℝ) (hA : r ≤ A) : Icc (t₀-r) (t₀+r) ⊆ Icc (t₀-A) (t₀+A) :=
      Icc_subset_Icc (sub_le_sub_left hA _) (add_le_add_right hA _)
    have hJ' (A : ℝ) (hA : r ≤ A) : Ioo (t₀-r) (t₀+r) ⊆ Ioo (t₀-A) (t₀+A) :=
      Ioo_subset_Ioo (sub_le_sub_left hA _) (add_le_add_right hA _)
    have hs₀ : p.1 ∈ Icc (-r) r := by
      refine abs_le.mp (le_min (abs_le.mpr ?_) (abs_le.mpr ?_))
      · exact ⟨(hrad p).1.1.le,(hrad p).1.2.le⟩
      · exact ⟨hp.1.1.le,hp.1.2.le⟩
    have ht : p.2 ∈ Icc (t₀-r) (t₀+r) := by
      have ha : |p.2-t₀| ≤ r := le_min (abs_le.mpr ⟨by linarith only [(hrad p).2.1],
        by linarith only [(hrad p).2.2]⟩) (abs_le.mpr ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩)
      exact ⟨by linarith only [(abs_le.mp ha).1], by linarith only [(abs_le.mp ha).2]⟩
    have hc (A : ℝ) (hA₀ : 0 < A) (hA : r ≤ A) :
        ContinuousOn (fun t => U A hA₀ (p.1,t)) (Icc (t₀-r) (t₀+r)) :=
      (hUc A hA₀).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hs A hA hs₀,hJ A hA ht⟩)
    have hU₀ := hU (radius p) (hr₀ p) p.1 (hs _ (min_le_left _ _) hs₀)
    have hU₁ := hU R hR p.1 (hs _ (min_le_right _ _) hs₀)
    exact scalarFlow_agree hf ht₀ (hc _ _ (min_le_left _ _)) (hc _ _ (min_le_right _ _))
      (fun t ht => hU₀.2 t (hJ' _ (min_le_left _ _) ht))
      (fun t ht => hU₁.2 t (hJ' _ (min_le_right _ _) ht)) (hU₀.1.trans hU₁.1.symm) ht
  have hEq (R : ℝ) (hR : 0 < R) (p : Plane)
      (hp : p ∈ Ioo (-R) R ×ˢ Ioo (t₀-R) (t₀+R)) : u =ᶠ[𝓝 p] U R hR :=
    mem_of_superset (isOpen_Ioo.prod isOpen_Ioo |>.mem_nhds hp) (fun q hq => hcompat R hR q hq)
  have hSmooth : ContDiff ℝ ∞ u := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    let R := radius p
    have hR := hr₀ p
    have hU' := hU R hR
    refine ((ray_contDiffOn ⟨sub_lt_self _ hR,lt_add_of_pos_right _ hR⟩ (hUc R hR)
      (fun s hs => (hU' s hs).1) (fun s hs => (hU' s hs).2)
      (fun _ _ _ _ _ _ _ _ => hf.contDiffAt)).contDiffAt
      (isOpen_Ioo.prod isOpen_Ioo |>.mem_nhds (hrad p))).congr_of_eventuallyEq (hEq R hR p (hrad p))
  have hinit (s : ℝ) : u (s,t₀) = s :=
    (hU (radius (s,t₀)) (hr₀ (s,t₀)) s ⟨(hrad (s,t₀)).1.1.le,(hrad (s,t₀)).1.2.le⟩).1
  have hode (s t : ℝ) : HasDerivAt (fun z => u (s,z)) (f (t,u (s,t))) t := by
    let p : Plane := (s,t)
    have hh := (hU (radius p) (hr₀ p) s ⟨(hrad p).1.1.le,(hrad p).1.2.le⟩).2 t (hrad p).2
    have hline : ContinuousAt (fun z : ℝ => (s,z)) t := continuousAt_const.prodMk continuousAt_id
    exact hh.congr_of_eventuallyEq ((hEq _ _ p (hrad p)).comp_tendsto hline.tendsto)
  refine ⟨u,hSmooth,hinit,hode,fun s t => ?_⟩
  let p : Plane := (s,t)
  let R := radius p
  have hR := hr₀ p
  exact ray_hasDerivAt_label (show t₀-R < t₀+R by linarith)
    ⟨by linarith,by linarith⟩ hSmooth.continuous.continuousOn (fun x _ => hinit x)
    (fun x _ z _ => hode x z) (fun _ _ _ _ _ _ _ _ => hf.contDiffAt.of_le (by simp))
    (hrad p).1 ⟨(hrad p).2.1.le,(hrad p).2.2.le⟩

end QG.Scalar.Barriers
