import QG.Scalar.Geometry.Spacetime.ClosedCausalPredecessors

/-! Compact selection of paired exterior extrema. The supplier for moving a
paired exterior point along a closed exterior predecessor is stated explicitly. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment

/-- Exterior pairs belong to the closure of the graph of the actual
identification. The two domain conditions are imposed only when applying
the geometry on the original open developments. -/
def pairedExterior {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (F : Identification A B σ) : Set (Four × Four) :=
  closure {z | z.1 ∈ F.source ∧ z.2 = F.toFun z.1} ∩ (F.sourceᶜ ×ˢ F.targetᶜ)

theorem isClosed_pairedExterior {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ) :
    IsClosed (pairedExterior F) :=
  isClosed_closure.inter
    (F.source_domain.isOpen.isClosed_compl.prod F.target_domain.isOpen.isClosed_compl)

/-- The closed graph criterion recovers the synchronized sequence used in
the boundary comparison interface. -/
theorem mem_pairedExterior_iff {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ) {u v : Four} :
    (u,v) ∈ pairedExterior F ↔ u ∉ F.source ∧ v ∉ F.target ∧
      ∃ x : ℕ → Four, (∀ n, x n ∈ F.source) ∧
        Tendsto x atTop (𝓝 u) ∧ Tendsto (F.toFun ∘ x) atTop (𝓝 v) := by
  constructor
  · intro hp
    obtain ⟨z,hz,hLim⟩ := mem_closure_iff_seq_limit.mp hp.1
    have hTarget : Tendsto (F.toFun ∘ (fun n => (z n).1)) atTop (𝓝 v) :=
      hLim.snd_nhds.congr (fun n => (hz n).2)
    exact ⟨hp.2.1,hp.2.2,fun n => (z n).1,fun n => (hz n).1,hLim.fst_nhds,hTarget⟩
  · rintro ⟨hu,hv,x,hx,hLim,hImg⟩
    refine ⟨mem_closure_iff_seq_limit.mpr ?_,⟨hu,hv⟩⟩
    exact ⟨fun n => (x n,F.toFun (x n)),fun n => ⟨hx n,rfl⟩,hLim.prodMk_nhds hImg⟩

/-- Both coordinates are closed predecessors of the respective output. -/
def PairedPrecedes (A B : Wait) (z p : Four × Four) : Prop :=
  (z.1,p.1) ∈ closure (towardsMarkedSliceGraph A) ∧
    (z.2,p.2) ∈ closure (towardsMarkedSliceGraph B)

private def pairedDateDistance (A B : Wait) (z : Four × Four) : ℝ :=
  |z.1.1-A.time| + |z.2.1-B.time|

private theorem pairedDateDistance_strict {A B : Wait} {CA CB : ℝ}
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hA : CausalSpeedBound A CA) (hB : CausalSpeedBound B CB)
    {q p : Four × Four} (h : PairedPrecedes A B q p) (hne : q ≠ p) :
    pairedDateDistance A B q < pairedDateDistance A B p := by
  by_cases hF : q.1 = p.1
  · have h₂ := towardsMarkedSliceGraph_closed_date_lt hCB hB h.2
      (fun he => hne (Prod.ext hF he))
    unfold pairedDateDistance
    rw [hF]
    exact add_lt_add_right h₂ _
  · have h₁ := towardsMarkedSliceGraph_closed_date_lt hCA hA h.1 hF
    by_cases hS : q.2 = p.2
    · unfold pairedDateDistance
      rw [hS]
      exact add_lt_add_left h₁ _
    · exact add_lt_add h₁ (towardsMarkedSliceGraph_closed_date_lt hCB hB h.2 hS)

/-- Among exterior pairs that precede the original pair in both waits,
the sum of the signed date distances has a minimizer. Any further strict
predecessor of this pair inside the same compact region is excluded. -/
theorem exists_minimal_paired_exterior {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ)
    {CA CB : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hA : CausalSpeedBound A CA) (hB : CausalSpeedBound B CB)
    {p : Four × Four} (hp : p ∈ pairedExterior F)
    (hpA : p.1.1 ∈ A.times) (hpB : p.2.1 ∈ B.times) :
    ∃ z ∈ pairedExterior F, PairedPrecedes A B z p ∧
      ∀ q ∈ pairedExterior F, PairedPrecedes A B q p → PairedPrecedes A B q z → q = z := by
  let K := ({r | (r,p.1) ∈ closure (towardsMarkedSliceGraph A)} ×ˢ
    {r | (r,p.2) ∈ closure (towardsMarkedSliceGraph B)}) ∩ pairedExterior F
  have hK : IsCompact K :=
    ((isCompact_towardsMarkedSliceGraph_closed_predecessors hCA hA p.1).prod
      (isCompact_towardsMarkedSliceGraph_closed_predecessors hCB hB p.2)).inter_right
      (isClosed_pairedExterior F)
  have hpK : p ∈ K := ⟨⟨subset_closure (self_mem_towardsMarkedSliceGraph hpA),
    subset_closure (self_mem_towardsMarkedSliceGraph hpB)⟩,hp⟩
  have hCont : Continuous (pairedDateDistance A B) :=
    (continuous_fst.fst.sub continuous_const).abs.add (continuous_snd.fst.sub continuous_const).abs
  obtain ⟨z,hz,hMin⟩ := hK.exists_isMinOn ⟨p,hpK⟩ hCont.continuousOn
  refine ⟨z,hz.2,hz.1,fun q hq hqp hqz => ?_⟩
  by_contra hne
  exact (pairedDateDistance_strict hCA hCB hA hB hqz hne).not_ge (hMin ⟨hqp,hq⟩)

/-- Geometric transport of exterior predecessors into paired exterior
predecessors in the original two developments. In the smooth spacetime
argument this is supplied along the achronal null generators. -/
def PairedExteriorPredecessorTransport {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ) : Prop :=
  ∀ z ∈ pairedExterior F, z.1 ∈ A.domain O → z.2 ∈ B.domain O' →
    (∀ q ∉ F.source, (q,z.1) ∈ closure (towardsMarkedSliceGraph A) →
      ∃ q', (q,q') ∈ pairedExterior F ∧ PairedPrecedes A B (q,q') z) ∧
    (∀ q' ∉ F.target, (q',z.2) ∈ closure (towardsMarkedSliceGraph B) →
      ∃ q, (q,q') ∈ pairedExterior F ∧ PairedPrecedes A B (q,q') z)

/-- If closed marked predecessors stay in the ambient developments, compose,
and transport across the paired boundary, compact selection supplies a
simultaneous exterior extremum. -/
theorem exists_paired_exterior_extrema {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (F : Identification A B σ)
    {CA CB : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hA : CausalSpeedBound A CA) (hB : CausalSpeedBound B CB)
    (hDomainA : ∀ {q p}, p ∈ A.domain O →
      (q,p) ∈ closure (towardsMarkedSliceGraph A) → q ∈ A.domain O)
    (hDomainB : ∀ {q p}, p ∈ B.domain O' →
      (q,p) ∈ closure (towardsMarkedSliceGraph B) → q ∈ B.domain O')
    (hComp : ∀ {r q p : Four × Four}, p.1 ∈ A.domain O → p.2 ∈ B.domain O' →
      PairedPrecedes A B r q → PairedPrecedes A B q p → PairedPrecedes A B r p)
    (hTransport : PairedExteriorPredecessorTransport F)
    {p : Four × Four} (hp : p ∈ pairedExterior F)
    (hpA : p.1 ∈ A.domain O) (hpB : p.2 ∈ B.domain O') :
    ∃ z ∈ pairedExterior F, z.1 ∈ A.domain O ∧ z.2 ∈ B.domain O' ∧
      (∀ q ∉ F.source, (q,z.1) ∈ closure (towardsMarkedSliceGraph A) → q = z.1) ∧
      (∀ q ∉ F.target, (q,z.2) ∈ closure (towardsMarkedSliceGraph B) → q = z.2) := by
  obtain ⟨z,hz,hzp,hMin⟩ := exists_minimal_paired_exterior F hCA hCB hA hB hp
    (interior_subset hpA).1 (interior_subset hpB).1
  have hzA := hDomainA hpA hzp.1
  have hzB := hDomainB hpB hzp.2
  obtain ⟨hAB,hBA⟩ := hTransport z hz hzA hzB
  refine ⟨z,hz,hzA,hzB,?_,?_⟩
  · intro q hq hqz
    obtain ⟨q',hPair,hToward⟩ := hAB q hq hqz
    exact congrArg Prod.fst (hMin (q,q') hPair (hComp hpA hpB hToward hzp) hToward)
  · intro q hq hqz
    obtain ⟨q',hPair,hToward⟩ := hBA q hq hqz
    exact congrArg Prod.snd (hMin (q',q) hPair (hComp hpA hpB hToward hzp) hToward)

end QG.Scalar.Geometry
