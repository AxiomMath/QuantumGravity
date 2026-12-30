import QG.Scalar.Geometry.Spacetime.ClosedCausalPushupUniform
import QG.Scalar.Geometry.Spacetime.BoundaryAttachment

/-! Closed causal predecessors in the original open marked developments. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

/-- A closed marked predecessor relation above the mark is a closed future
reach. The analogous statement below the mark reverses its endpoints. -/
theorem marked_predecessor_closed_future {A : Wait} {C : ℝ} (hSpeed : CausalSpeedBound A C)
    {r p : Four} (hrp : (r,p) ∈ closure (towardsMarkedSliceGraph A)) :
    (A.time < p.1 → (r,p) ∈ closure (futureReachGraph A)) ∧
    (p.1 < A.time → (p,r) ∈ closure (futureReachGraph A)) := by
  obtain ⟨z,hz,hLim⟩ := mem_closure_iff_seq_limit.mp hrp
  constructor
  · intro hp
    apply mem_closure_of_tendsto hLim
    filter_upwards [hLim.snd_nhds.fst_nhds.eventually (isOpen_Ioi.mem_nhds hp)] with n hn
    rcases (hz n).2 with h | h
    · exact h.2
    · exact (hn.not_ge ((reaches_of_speed_bound hSpeed h.2).1.trans h.1)).elim
  · intro hp
    apply mem_closure_of_tendsto (hLim.snd_nhds.prodMk_nhds hLim.fst_nhds)
    filter_upwards [hLim.snd_nhds.fst_nhds.eventually (isOpen_Iio.mem_nhds hp)] with n hn
    rcases (hz n).2 with h | h
    · exact (hn.not_ge (h.1.trans (reaches_of_speed_bound hSpeed h.2).1)).elim
    · exact h.2

/-- The closed marked relation is transitive when its terminal point is
in the original open strip. -/
theorem closed_marked_predecessor_trans {c : Constants} {A : Wait}
    (hS : SolvedWait c A) (hI : OrdConnected A.times) {C κ : ℝ}
    (hC₀ : 0 ≤ C) (hC : C ≤ 9) (hκ : 0 < κ) (hSpeed : CausalSpeedBound A C)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    (hMixed : VerticalConeMargin A C κ) (hComp : ClosedCausalComposition A)
    {r q p : Four} (hp : p.1 ∈ A.times)
    (hrq : (r,q) ∈ closure (towardsMarkedSliceGraph A))
    (hqp : (q,p) ∈ closure (towardsMarkedSliceGraph A)) :
    (r,p) ∈ closure (towardsMarkedSliceGraph A) := by
  have hqDate := (towards_marked_slice_closed_speed hC₀ hSpeed hqp).1
  have hq : q.1 ∈ A.times := hI.uIcc_subset A.time_mem hp hqDate
  have hPair := marked_predecessor_closed_future hSpeed hqp
  rcases lt_trichotomy A.time p.1 with hAbove | hMark | hBelow
  · rw [uIcc_of_le hAbove.le] at hqDate
    have hLim : Tendsto (fun t : ℝ => (r,(t,p.2))) (𝓝[>] p.1) (𝓝 (r,p)) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left
        nhdsWithin_le_nhds
    apply isClosed_closure.mem_of_tendsto hLim
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hS.times_open.mem_nhds hp),
      self_mem_nhdsWithin] with t ht ht'
    have hR := (eventually_reaches_of_closed_future_clock hS hI hC₀ hC hκ hSpeed hVert hMixed
      hq hp (hPair.1 hAbove) hq ht (Or.inl ⟨rfl,ht'⟩)).self_of_nhds
    exact hComp hrq ⟨hq,Or.inl ⟨hqDate.1,hR⟩⟩
  · have he : q = p := by
      by_contra hne
      have hlt := towardsMarkedSliceGraph_closed_date_lt hC₀ hSpeed hqp hne
      rw [← hMark,sub_self,abs_zero] at hlt
      exact (abs_nonneg _).not_gt hlt
    exact he ▸ hrq
  · rw [uIcc_comm,uIcc_of_le hBelow.le] at hqDate
    have hLim : Tendsto (fun t : ℝ => (r,(t,p.2))) (𝓝[<] p.1) (𝓝 (r,p)) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left
        nhdsWithin_le_nhds
    apply isClosed_closure.mem_of_tendsto hLim
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hS.times_open.mem_nhds hp),
      self_mem_nhdsWithin] with t ht ht'
    have hR := (eventually_reaches_of_closed_future_clock hS hI hC₀ hC hκ hSpeed hVert hMixed
      hp hq (hPair.2 hBelow) ht hq (Or.inr ⟨ht',rfl⟩)).self_of_nhds
    exact hComp hrq ⟨hq,Or.inr ⟨hqDate.2,hR⟩⟩

private theorem development_of_marked_reaches {A : Wait} {O : Set Space3}
    {C : ℝ} (hSpeed : CausalSpeedBound A C) {q p : Four}
    (hp : p ∈ development A.metric A.times A.time O)
    (hqp : (q,p) ∈ towardsMarkedSliceGraph A) :
    q ∈ development A.metric A.times A.time O := by
  refine ⟨hqp.1,fun x hx => ?_⟩
  rcases hqp.2 with ⟨hAbove,hqp⟩ | ⟨hBelow,hpq⟩
  · apply hp.2 x
    refine Or.inl ?_
    rcases hx with hxq | hqx
    · exact hxq.trans hqp
    · have he : (A.time,x) = q := by
        have h := reaches_of_speed_bound hSpeed hqx
        have hT : A.time = q.1 := le_antisymm hAbove h.1
        have hSpace : x = q.2 := sub_eq_zero.mp (norm_le_zero_iff.mp (by
          simpa only [hT,sub_self,mul_zero] using h.2))
        exact Prod.ext hT hSpace
      exact he.symm ▸ hqp
  · apply hp.2 x
    refine Or.inr ?_
    rcases hx with hxq | hqx
    · have he : q = (A.time,x) := by
        have h := reaches_of_speed_bound hSpeed hxq
        have hT : q.1 = A.time := le_antisymm hBelow h.1
        have hSpace : q.2 = x := sub_eq_zero.mp (norm_le_zero_iff.mp (by
          simpa only [hT,sub_self,mul_zero] using h.2))
        exact Prod.ext hT hSpace
      exact he ▸ hpq
    · exact hpq.trans hqx

/-- Closed causal predecessors toward the mark stay in the interior of the
original development. A strict outward displacement of the terminal point
within the development gives a neighborhood of the predecessor. -/
theorem closed_marked_predecessor_mem_domain {c : Constants} {A : Wait}
    (hS : SolvedWait c A) (hI : OrdConnected A.times) {C κ : ℝ}
    (hC₀ : 0 ≤ C) (hC : C ≤ 9) (hκ : 0 < κ) (hSpeed : CausalSpeedBound A C)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    (hMixed : VerticalConeMargin A C κ)
    {O : Set Space3} {U : Set Four} (hU : IsSubdevelopment A O U)
    {q p : Four} (hp : p ∈ A.domain O)
    (hqp : (q,p) ∈ closure (towardsMarkedSliceGraph A)) :
    q ∈ A.domain O := by
  have hqDate := (towards_marked_slice_closed_speed hC₀ hSpeed hqp).1
  have hpT := (interior_subset hp).1
  have hqT := hI.uIcc_subset A.time_mem hpT hqDate
  have hPair := marked_predecessor_closed_future hSpeed hqp
  have hNear :
      ∀ᶠ t : ℝ in 𝓝 p.1, (t,p.2) ∈ A.domain O :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (isOpen_interior.mem_nhds hp)
  rcases lt_trichotomy A.time p.1 with hAbove | hMark | hBelow
  · rw [uIcc_of_le hAbove.le] at hqDate
    obtain ⟨t,ht,ht'⟩ := ((eventually_nhdsWithin_of_eventually_nhds hNear :
      ∀ᶠ t : ℝ in 𝓝[>] p.1, (t,p.2) ∈ A.domain O).and self_mem_nhdsWithin).exists
    have hExt := eventually_reaches_of_closed_future_clock hS hI hC₀ hC hκ hSpeed hVert hMixed
      hqT hpT (hPair.1 hAbove) hqT (interior_subset ht).1 (Or.inl ⟨rfl,ht'⟩)
    rcases eq_or_lt_of_le hqDate.1 with hqMark | hqAbove
    · have hR := hExt.self_of_nhds
      have he : (A.time,q.2) = q := Prod.ext hqMark rfl
      have hx := (interior_subset ht).2 q.2 (Or.inl (he.symm ▸ hR))
      exact hU.inside (he ▸ hU.slice q.2 hx)
    · rw [Wait.domain,mem_interior_iff_mem_nhds]
      have hEv := (tendsto_id.prodMk_nhds (y := (t,p.2)) tendsto_const_nhds).eventually hExt
      filter_upwards [hEv,continuous_fst.continuousAt.tendsto.eventually (hS.times_open.mem_nhds hqT),
        continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hqAbove)] with x hx hxT hxAbove
      exact development_of_marked_reaches hSpeed (interior_subset ht) ⟨hxT,Or.inl ⟨hxAbove.le,hx⟩⟩
  · have he : q = p := by
      by_contra hne
      have hlt := towardsMarkedSliceGraph_closed_date_lt hC₀ hSpeed hqp hne
      rw [← hMark,sub_self,abs_zero] at hlt
      exact (abs_nonneg _).not_gt hlt
    exact he.symm ▸ hp
  · rw [uIcc_comm,uIcc_of_le hBelow.le] at hqDate
    obtain ⟨t,ht,ht'⟩ := ((eventually_nhdsWithin_of_eventually_nhds hNear :
      ∀ᶠ t : ℝ in 𝓝[<] p.1, (t,p.2) ∈ A.domain O).and self_mem_nhdsWithin).exists
    have hExt := eventually_reaches_of_closed_future_clock hS hI hC₀ hC hκ hSpeed hVert hMixed
      hpT hqT (hPair.2 hBelow) (interior_subset ht).1 hqT (Or.inr ⟨ht',rfl⟩)
    rcases eq_or_lt_of_le hqDate.2 with hqMark | hqBelow
    · have hR := hExt.self_of_nhds
      have he : (A.time,q.2) = q := Prod.ext hqMark.symm rfl
      have hx := (interior_subset ht).2 q.2 (Or.inr (he.symm ▸ hR))
      exact hU.inside (he ▸ hU.slice q.2 hx)
    · rw [Wait.domain,mem_interior_iff_mem_nhds]
      have hEv := (tendsto_const_nhds.prodMk_nhds (y := q) tendsto_id :
        Tendsto (fun x : Four => ((t,p.2),x)) (𝓝 q) (𝓝 ((t,p.2),q))).eventually hExt
      filter_upwards [hEv,continuous_fst.continuousAt.tendsto.eventually (hS.times_open.mem_nhds hqT),
        continuous_fst.continuousAt.tendsto.eventually (isOpen_Iio.mem_nhds hqBelow)] with x hx hxT hxBelow
      exact development_of_marked_reaches hSpeed (interior_subset ht) ⟨hxT,Or.inr ⟨hxBelow.le,hx⟩⟩

end QG.Scalar.Geometry
