import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkNear
import QG.Scalar.Scattering.Trees.Expansion.FastTreeOperator

/-! A single split or join cannot connect the neighbourhoods of the separated hard pairs. -/

noncomputable section

open Set Metric TopologicalSpace

namespace QG.Scalar.Scattering

open ScalarModel

private theorem softMarkApart_spatial {n : ℕ} (k : Shell n) :
    (total k).2 = ∑ i, k i := by
  simp only [total, Prod.snd_sum, nullVec]

private theorem softMarkApart_incident_spatial {m : ℕ} (k : Shell (m+2)) :
    (total (fastTreeIncident k)).2 = (total k).2 := by
  simp only [softMarkApart_spatial, fastTreeIncident, Fin.sum_cons]
  rw [Fin.sum_univ_succ (f := k), Fin.sum_univ_succ (f := fun i => k i.succ)]
  simp only [Fin.tail, ← Fin.succ_zero_eq_one, add_assoc]

private theorem softMarkApart_pair_total {p q : Shell 2}
    (h : (total p).2 = (total q).2) (i j : Fin 2) (hleg : p i = q j) :
    total p = total q := by
  have hsplit (u : Shell 2) (s : Fin 2) :
      total u = nullVec (u s) + nullVec (u (Fin.rev s)) := by
    fin_cases s <;> simp [total, Fin.sum_univ_two, add_comm]
  rw [hsplit p i, hsplit q j] at h ⊢
  rw [hleg] at h ⊢
  have he : q j + p (Fin.rev i) = q j + q (Fin.rev j) := h
  rw [add_left_cancel he]

private theorem softMarkApart_pair_floor {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ d > (0 : ℝ), ∀ p ∈ P, d ≤ dist (p 0) (p 1) := by
  obtain ⟨hP, _, a, ha, hhard, _, _⟩ := h
  have hsep : ∀ p ∈ P, 0 < dist (p 0) (p 1) := by
    intro p hp
    apply dist_pos.mpr
    intro he
    have htotal : total p = (2 : ℝ) • nullVec (p 0) := by
      rw [total, Fin.sum_univ_two, ← he, two_smul]
    have hm : a ≤ invariantMass (total p) := (hhard p hp).2
    rw [htotal, invariantMass_smul _ (by norm_num)] at hm
    simp [invariantMass, Boson.minkowski_null_self] at hm
    exact (not_le_of_gt ha) hm
  have hcont : Continuous (fun p : Shell 2 => dist (p 0) (p 1)) :=
    (continuous_apply (0 : Fin 2)).dist (continuous_apply (1 : Fin 2))
  exact hP.exists_forall_le' hcont.continuousOn hsep

/-- The incident and daughter shells cannot lie near the two separated hard
pairs. Both hard legs on the incident side have distinct matches, so one is
a spectator shared with the daughter shell. -/
theorem softMark_apart {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ δ > (0 : ℝ), ∀ {m : ℕ} (k : Shell (m+2)),
      softMarkNear P δ (fastTreeIncident k) → ¬softMarkNear Q δ k := by
  classical
  let tag (i : Fin 2) (p : Shell 2) := ((total p).2, p i)
  let tags (E : Set (Shell 2)) := ⋃ i : Fin 2, tag i '' E
  have hTag (i : Fin 2) : Continuous (tag i) := by
    apply Continuous.prodMk _ (continuous_apply i)
    unfold total nullVec
    fun_prop
  have hTags {E : Set (Shell 2)} (hE : IsCompact E) : IsCompact (tags E) :=
    isCompact_iUnion fun i => hE.image (hTag i)
  have hDisjoint : Disjoint (tags P) (tags Q) := by
    apply Set.disjoint_left.mpr
    intro v hvP hvQ
    obtain ⟨i, p, hp, hpv⟩ := mem_iUnion.mp hvP
    obtain ⟨j, q, hq, hqv⟩ := mem_iUnion.mp hvQ
    have he := hpv.trans hqv.symm
    have hleg : p i = q j := congrArg Prod.snd he
    have ht := softMarkApart_pair_total (congrArg Prod.fst he) i j hleg
    exact hard_no_shared_leg le_rfl le_rfl h hp hq ht i j hleg
  obtain ⟨η, hη, hThick⟩ := hDisjoint.exists_thickenings (hTags h.1) (hTags h.2.1).isClosed
  obtain ⟨d, hd, hDist⟩ := softMarkApart_pair_floor h
  obtain ⟨a, ha, hLeg, _, _⟩ := h.2.2
  let δ := min η (min (a/2) (d/2))
  have hδη : δ ≤ η := min_le_left _ _
  have hδa : δ ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ d/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min hη (lt_min (half_pos ha) (half_pos hd)), ?_⟩
  intro m k hNearP hNearQ
  obtain ⟨p, hp, hPT, hPL⟩ := hNearP
  obtain ⟨q, hq, hQT, hQL⟩ := hNearQ
  have hMatch (i : Fin 2) : ∃ l : Fin (m+1), dist (fastTreeIncident k l) (p i) < δ := by
    have hi : p i ∈ softLegs p := mem_insert_of_mem _ (mem_range_self i)
    have he : hausdorffDist (softLegs (fastTreeIncident k) : Set Space3) (softLegs p) < δ := hPL
    obtain ⟨v, hv, hvi⟩ := exists_dist_lt_of_hausdorffDist_lt' hi he
      (edist_ne_top (softLegs (fastTreeIncident k)) (softLegs p))
    rcases (show v = 0 ∨ v ∈ range (fastTreeIncident k) from hv) with rfl | ⟨l, rfl⟩
    · rw [dist_zero_left] at hvi
      have ha' := (hLeg p hp).1 i
      linarith
    · exact ⟨l, hvi⟩
  choose f hf using hMatch
  have hDistinct : f 0 ≠ f 1 := by
    intro he
    have h₀ := hf 0
    rw [he, dist_comm] at h₀
    have hlt := (dist_triangle (p 0) (fastTreeIncident k (f 1)) (p 1)).trans_lt
      (add_lt_add h₀ (hf 1))
    linarith [hDist p hp]
  have hSpectator (i : Fin 2) (hi : f i ≠ 0) :
      ∃ l : Fin m, dist (k l.succ.succ) (p i) < δ := by
    refine Fin.cases (motive := fun j => j ≠ 0 →
      dist (fastTreeIncident k j) (p i) < δ → ∃ l : Fin m, dist (k l.succ.succ) (p i) < δ)
      (fun h₀ _ => (h₀ rfl).elim) (fun l _ hClose => ⟨l, ?_⟩) (f i) hi (hf i)
    simpa only [fastTreeIncident, Fin.cons_succ, Fin.tail] using hClose
  obtain ⟨i, l, hCloseP⟩ : ∃ i : Fin 2, ∃ l : Fin m, dist (k l.succ.succ) (p i) < δ := by
    by_cases h₀ : f 0 = 0
    · exact ⟨1, hSpectator 1 (fun h₁ => hDistinct (h₀.trans h₁.symm))⟩
    · exact ⟨0, hSpectator 0 h₀⟩
  let s := k l.succ.succ
  have hs : s ∈ softLegs k := mem_insert_of_mem _ (mem_range_self _)
  have hdist : hausdorffDist (softLegs q : Set Space3) (softLegs k) < δ := by
    rw [hausdorffDist_comm]
    exact hQL
  obtain ⟨v, hv, hvs⟩ := exists_dist_lt_of_hausdorffDist_lt' hs hdist
    (edist_ne_top (softLegs q) (softLegs k))
  obtain ⟨j, hCloseQ⟩ : ∃ j : Fin 2, dist s (q j) < δ := by
    rcases (show v = 0 ∨ v ∈ range q from hv) with rfl | ⟨j, rfl⟩
    · have h₀ := (dist_triangle (p i) s 0).trans_lt
        (add_lt_add (by simpa only [dist_comm] using hCloseP : dist (p i) s < δ)
          (by simpa only [dist_comm] using hvs : dist s 0 < δ))
      rw [dist_zero_right] at h₀
      linarith [(hLeg p hp).1 i]
    · exact ⟨j, by simpa only [dist_comm] using hvs⟩
  let center := ((total k).2, s)
  have hPNear : center ∈ thickening η (tags P) := by
    refine mem_thickening_iff.mpr ⟨tag i p, mem_iUnion.mpr ⟨i, mem_image_of_mem _ hp⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    rw [softMarkApart_incident_spatial] at hPT
    exact ⟨hPT.trans_le hδη, hCloseP.trans_le hδη⟩
  have hQNear : center ∈ thickening η (tags Q) := by
    refine mem_thickening_iff.mpr ⟨tag j q, mem_iUnion.mpr ⟨j, mem_image_of_mem _ hq⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hQT.trans_le hδη, hCloseQ.trans_le hδη⟩
  exact Set.disjoint_left.mp hThick hPNear hQNear

end QG.Scalar.Scattering
