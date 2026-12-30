import QG.Scalar.Geometry.Spacetime.CausalSeedAssembly

/-! Vertical timelike access to the relative boundary of an attached
development in an actual comparison strip. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

theorem metricPair_continuousAt_with_tangent {g : Metric4} {q : Four}
    (hg : ∀ i j, ContinuousAt (fun p => g p i j) q)
    (v : Four) : ContinuousAt (fun z : Four × Four => metricPair (g z.1) z.2 z.2) (q,v) := by
  have hsum (s : Finset Index) (f : Index → Four × Four → ℝ)
      (hf : ∀ i ∈ s, ContinuousAt (f i) (q,v)) :
      ContinuousAt (fun z => ∑ i ∈ s, f i z) (q,v) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : Four × Four => (0 : ℝ)) (q,v))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
  unfold metricPair
  refine hsum Finset.univ (fun i z => ∑ j, g z.1 i j * at4 z.2 i * at4 z.2 j) ?_
  intro i _
  refine hsum Finset.univ (fun j z => g z.1 i j * at4 z.2 i * at4 z.2 j) ?_
  intro j _
  simp only [← coordinate_apply]
  have hg' : ContinuousAt (fun z : Four × Four => g z.1 i j) (q,v) :=
    (hg i j).comp_of_eq (f := Prod.fst) continuousAt_fst rfl
  have hcoord (k : Index) :
      ContinuousAt (fun z : Four × Four => coordinate k z.2) (q,v) :=
    ((coordinate k).continuous.comp continuous_snd).continuousAt
  exact (hg'.mul (hcoord i)).mul (hcoord j)

private def affinePath (p q : Four) (t : ℝ) : Four := p + t • (q-p)

private theorem affinePath_derivative (p q : Four) (t : ℝ) :
    HasDerivAt (affinePath p q) (q-p) t := by
  have hv : HasDerivAt (fun t : ℝ => t • (q-p)) (q-p) t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (q-p)
  exact hv.const_add p

set_option maxHeartbeats 600000 in
/-- A strictly future affine causal piece in the open strip remains a
causal piece when its endpoints are moved slightly. -/
private theorem eventually_causalPiece_of_affine_timelike {c : Constants} {A : Wait}
    (hS : SolvedWait c A) {p q : Four} (ht : p.1 < q.1)
    (hAff : ∀ t ∈ Icc (0 : ℝ) 1, (affinePath p q t).1 ∈ A.times ∧
      metricPair (A.metric (affinePath p q t)) (q-p) (q-p) < 0) :
    ∀ᶠ z : Four × Four in 𝓝 (p,q), causalPiece A.metric A.times z.1 z.2 := by
  let path : (Four × Four) × ℝ → Four := fun z => affinePath z.1.1 z.1.2 z.2
  let vel : (Four × Four) × ℝ → Four := fun z => z.1.2-z.1.1
  have hp : Continuous path := continuous_fst.fst.add
    (continuous_snd.smul (continuous_fst.snd.sub continuous_fst.fst))
  have hv : Continuous vel := continuous_fst.snd.sub continuous_fst.fst
  have hstrip := hS.times_open.prod (isOpen_univ : IsOpen (univ : Set Space3))
  have hAll : ∀ᶠ z : Four × Four in 𝓝 (p,q), ∀ t ∈ Icc (0 : ℝ) 1,
      (path (z,t)).1 ∈ A.times ∧ metricPair (A.metric (path (z,t))) (vel (z,t)) (vel (z,t)) < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht'
    obtain ⟨h₁,h₂⟩ := hAff t ht'
    have hcont := metricPair_continuousAt_with_tangent (v := q-p) (q := affinePath p q t) (g := A.metric)
      (fun i j => ((hS.metric_smooth i j).continuousOn).continuousAt (hstrip.mem_nhds ⟨h₁,mem_univ _⟩))
    have hpair : ContinuousAt (fun z => (path z,vel z)) ((p,q),t) :=
      (hp.prodMk hv).continuousAt
    have he :
        ContinuousAt (fun z => metricPair (A.metric (path z)) (vel z) (vel z)) ((p,q),t) := by
      exact ContinuousAt.comp_of_eq
        (f := fun z : (Four × Four) × ℝ => (path z, vel z)) hcont hpair rfl
    have ht₁ : ∀ᶠ z in 𝓝 ((p,q),t), (path z).1 ∈ A.times :=
      hp.fst.continuousAt.tendsto.eventually (hS.times_open.mem_nhds h₁)
    have ht₂ : ∀ᶠ z in 𝓝 ((p,q),t), metricPair (A.metric (path z)) (vel z) (vel z) < 0 :=
      he.tendsto.eventually (p := fun m : ℝ => m < 0) (isOpen_Iio.mem_nhds h₂)
    exact ht₁.and ht₂
  have hdate : ∀ᶠ z : Four × Four in 𝓝 (p,q), z.1.1 < z.2.1 :=
    (isOpen_lt continuous_fst.fst continuous_snd.fst).mem_nhds ht
  filter_upwards [hAll,hdate] with z hZ hdate
  refine ⟨affinePath z.1 z.2, by simp [affinePath], by simp [affinePath], ?_, ?_⟩
  · exact contDiff_const.add (contDiff_id.smul contDiff_const)
  · intro t ht'
    rw [(affinePath_derivative z.1 z.2 t).deriv]
    exact ⟨(hZ t ht').1, sub_nonneg.mpr hdate.le, (hZ t ht').2.le⟩

/-- Vertical line segments along a strictly timelike coordinate line are
stable under perturbations of both endpoints. -/
theorem eventually_causalPiece_of_vertical_timelike {c : Constants} {A : Wait}
    (hS : SolvedWait c A) (hI : OrdConnected A.times)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    {s t : ℝ} (hs : s ∈ A.times) (ht : t ∈ A.times) (hst : s < t) (r : Space3) :
    ∀ᶠ z : Four × Four in 𝓝 ((s,r),(t,r)), causalPiece A.metric A.times z.1 z.2 := by
  refine eventually_causalPiece_of_affine_timelike hS hst fun a ha => ?_
  have hIn : (affinePath (s,r) (t,r) a).1 ∈ A.times := by
    apply hI.out hs ht
    change s ≤ s + a * (t-s) ∧ s + a * (t-s) ≤ t
    exact ⟨by nlinarith only [mul_nonneg ha.1 (sub_nonneg.mpr hst.le)],
      by nlinarith only [mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hst.le)]⟩
  refine ⟨hIn,?_⟩
  have he : ((t,r) : Four) - (s,r) = (t-s) • ((1,0) : Four) := by
    ext <;> simp [smul_eq_mul]
  rw [he]
  have hq : metricPair (A.metric (affinePath (s,r) (t,r) a)) ((t-s) • (1,0)) ((t-s) • (1,0)) =
      (t-s)^2 * metricPair (A.metric (affinePath (s,r) (t,r) a)) (1,0) (1,0) := by
    simp only [metricPair, ← coordinate_apply, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hst)) (hVert _ hIn)

/-- A relative exterior limit lies off the original marked slice. The open
vertical segment from that slice to the limit belongs to the identification. -/
theorem Identification.vertical_access_to_exterior_limit {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hS : SolvedWait c A) (hI : OrdConnected A.times)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    {x : ℕ → Four} {u : Four} (hx : ∀ n, x n ∈ F.source) (hu : Tendsto x atTop (𝓝 u))
    (huDom : u ∈ A.domain O) (huOut : u ∉ F.source) :
    u.1 ≠ A.time ∧
      (∀ s : ℝ, A.time ≤ s → s < u.1 → (s,u.2) ∈ F.source) ∧
      (∀ s : ℝ, u.1 < s → s ≤ A.time → (s,u.2) ∈ F.source) := by
  have huDev := (interior_subset huDom : u ∈ development A.metric A.times A.time O)
  refine ⟨?_,?_,?_⟩
  · intro he
    have hU : (A.time,u.2) = u := Prod.ext he.symm rfl
    have hRO := huDev.2 u.2 (Or.inl (hU.symm ▸ Relation.ReflTransGen.refl))
    exact huOut (hU ▸ F.source_domain.slice u.2 hRO)
  · intro s hs hsu
    have hst := hI.out A.time_mem huDev.1 ⟨hs,hsu.le⟩
    have hev := eventually_causalPiece_of_vertical_timelike hS hI hVert hst huDev.1 hsu u.2
    have hpair : Tendsto (fun n => ((s,u.2),x n)) atTop (𝓝 ((s,u.2),u)) :=
      tendsto_const_nhds.prodMk_nhds hu
    obtain ⟨n,hn⟩ := (hpair.eventually hev).exists
    exact F.source_domain.towardsSlice (x n) (hx n) (s,u.2) hst
      (Or.inl ⟨hs,Relation.ReflTransGen.single hn⟩)
  · intro s hus hs
    have hst := hI.out huDev.1 A.time_mem ⟨hus.le,hs⟩
    have hev := eventually_causalPiece_of_vertical_timelike hS hI hVert huDev.1 hst hus u.2
    have hpair : Tendsto (fun n => (x n,(s,u.2))) atTop (𝓝 (u,(s,u.2))) :=
      hu.prodMk_nhds tendsto_const_nhds
    obtain ⟨n,hn⟩ := (hpair.eventually hev).exists
    exact F.source_domain.towardsSlice (x n) (hx n) (s,u.2) hst
      (Or.inr ⟨hs,Relation.ReflTransGen.single hn⟩)

end QG.Scalar.Geometry
