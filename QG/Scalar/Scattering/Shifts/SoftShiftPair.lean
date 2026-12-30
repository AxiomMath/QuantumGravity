import QG.Scalar.Scattering.SoftLimits.Packets.Hard
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
import QG.Scalar.Scattering.Shifts.SoftShiftRegion

/-! Lifting Hausdorff proximity to ordered shells up to permutation. -/

noncomputable section
open Set Metric

namespace QG.Scalar.Scattering
open ScalarModel

/-- On the hard two-body set, Hausdorff proximity of the soft-leg sets
puts the two-body shell within the prescribed neighborhood up to permutation. -/
theorem softShift_pair_near {U V Q : Set (Shell 2)} (h : Hard U V)
    {δ : ℝ} (hδ : 0 < δ)
    (hQ : ∀ q ∈ V, ∀ y, dist y q ≤ δ → y ∈ Q) :
    ∃ η > (0 : ℝ), ∀ p : Shell 2,
      softLegs p ∈ Metric.thickening η (softLegs '' V) →
      p ∈ permutedShellSet Q := by
  classical
  obtain ⟨_, hV, a, ha, _, hhard, _⟩ := h
  have hsep : ∀ q ∈ V, 0 < dist (q 0) (q 1) := by
    intro q hq
    apply dist_pos.mpr
    intro he
    have htotal : total q = (2 : ℝ) • nullVec (q 0) := by
      rw [total, Fin.sum_univ_two, ← he, two_smul]
    have hm : a ≤ invariantMass (total q) := (hhard q hq).2
    rw [htotal, invariantMass_smul _ (by norm_num)] at hm
    simp [invariantMass, Boson.minkowski_null_self] at hm
    exact (not_le_of_gt ha) hm
  have hcont : Continuous (fun q : Shell 2 => dist (q 0) (q 1)) :=
    (continuous_apply (0 : Fin 2)).dist (continuous_apply (1 : Fin 2))
  obtain ⟨d, hd, hdist⟩ := hV.exists_forall_le' hcont.continuousOn hsep
  let η := min δ (min a (d / 2))
  have hηδ : η ≤ δ := min_le_left _ _
  have hηa : η ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hηd : η ≤ d / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, lt_min hδ (lt_min ha (half_pos hd)), ?_⟩
  intro p hp
  obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ := Metric.mem_thickening_iff.mp hp

  -- Match each hard leg to a point of the soft-leg set and exclude the adjoined zero.
  have hmatch (i : Fin 2) : ∃ j : Fin 2, dist (p j) (q i) < η := by
    have hi : q i ∈ softLegs q := mem_insert_of_mem _ (mem_range_self i)
    have hpq' : hausdorffDist (softLegs p : Set Space3) (softLegs q) < η := hpq
    obtain ⟨v, hv, hiv⟩ := exists_dist_lt_of_hausdorffDist_lt' hi hpq'
      (edist_ne_top (softLegs p) (softLegs q))
    rcases (show v = 0 ∨ v ∈ range p from hv) with rfl | ⟨j, rfl⟩
    · rw [dist_zero_left] at hiv
      exact (not_lt_of_ge (hηa.trans ((hhard q hq).1 i)) hiv).elim
    · exact ⟨j, hiv⟩
  choose f hf using hmatch

  -- If both legs matched the same slot, they would be less than d apart.
  have hne : f 0 ≠ f 1 := by
    intro he
    have h₀ := hf 0
    rw [he, dist_comm] at h₀
    have hlt := (dist_triangle (q 0) (p (f 1)) (q 1)).trans_lt (add_lt_add h₀ (hf 1))
    have hbound : d ≤ dist (q 0) (q 1) := hdist q hq
    linarith
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hne hij).elim
    | exact (hne hij.symm).elim
  let σ : Equiv.Perm (Fin 2) := Equiv.ofBijective f hinj.bijective_of_finite
  refine ⟨σ, hQ q hq _ ((dist_pi_le_iff hδ.le).mpr fun i => ?_)⟩
  exact (hf i).le.trans hηδ

end QG.Scalar.Scattering
