import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
import QG.Scalar.Scattering.Shifts.SoftShiftRegion

/-! The shared spectator of two spatially conserving triples must be soft. -/

noncomputable section
open Set Metric

namespace QG.Scalar.Scattering
open ScalarModel

open private softLegs_disjoint from QG.Scalar.Scattering.Shifts.SoftShiftRegion

private theorem firstTwo_comp_of_fixes_last (p : Shell 3) (σ : Equiv.Perm (Fin 3))
    (hσ : σ 2 = 2) : ∃ τ : Equiv.Perm (Fin 2), firstTwo (p ∘ σ) = firstTwo p ∘ τ := by
  have hlt (i : Fin 2) : (σ i.castSucc).val < 2 := by
    have hn : σ i.castSucc ≠ 2 := by
      rw [← hσ]
      exact σ.injective.ne (Fin.castSucc_ne_last i)
    have hi := (σ i.castSucc).isLt
    by_contra! h
    exact hn (Fin.ext (by omega))
  let f (i : Fin 2) : Fin 2 := (σ i.castSucc).castLT (hlt i)
  have hf (i : Fin 2) : (f i).castSucc = σ i.castSucc := Fin.castSucc_castLT _ _
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.castSucc_injective _
    apply σ.injective
    simpa only [hf] using congrArg (fun k : Fin 2 => k.castSucc) hij
  refine ⟨Equiv.ofBijective f hinj.bijective_of_finite, ?_⟩
  have hfirst (k : Shell 3) (i : Fin 2) : firstTwo k i = k i.castSucc := by
    fin_cases i <;> rfl
  funext i
  simp only [hfirst, Function.comp_apply]
  exact congrArg p (hf i).symm

private theorem softSpectator_hard_slot (p : Shell 3) (σ : Equiv.Perm (Fin 3))
    {a : ℝ} (hlegs : ∀ i, a ≤ ‖firstTwo (p ∘ σ) i‖) (hσ : σ 2 ≠ 2) :
    ∃ r : Space3, a ≤ ‖p 2‖ ∧ (total p).2 = p 2 + r + p (σ 2) ∧
      softLegs (![p 2, r] : Shell 2) = softLegs (firstTwo (p ∘ σ)) := by
  have ht : (total p).2 = p (σ 0) + p (σ 1) + p (σ 2) := by
    rw [← total_perm σ p]
    simp [total, Fin.sum_univ_three, nullVec, Function.comp_apply]
  obtain ⟨i, hi⟩ := σ.surjective 2
  fin_cases i
  · change σ 0 = 2 at hi
    refine ⟨p (σ 1), ?_, ?_, ?_⟩
    · simpa [firstTwo, Function.comp_apply, hi] using hlegs 0
    · simpa [hi] using ht
    · simp [firstTwo, Function.comp_apply, hi]
  · change σ 1 = 2 at hi
    refine ⟨p (σ 0), ?_, ?_, ?_⟩
    · simpa [firstTwo, Function.comp_apply, hi] using hlegs 1
    · simpa [hi, add_comm (p (σ 0)) (p 2)] using ht
    · rw [← softLegs_perm (Equiv.swap (0 : Fin 2) 1) (firstTwo (p ∘ σ))]
      congr 1
      funext j
      fin_cases j <;> simp [firstTwo, Function.comp_apply, hi]
  · exact (hσ hi).elim

/-- Two triples with the same spatial total and last leg, supported on the
permutations of opposite hard pairs with small soft legs, share the soft leg. -/
theorem softSpectator_only {U V : Set (Shell 2)} (h : Hard U V) :
    ∃ δ > (0 : ℝ), ∀ I J : Set ℝ, I ⊆ Iic δ → J ⊆ Iic δ →
      ∀ p q : Shell 3,
        p ∈ permutedShellSet {k : Shell 3 | firstTwo k ∈ U ∧ ‖k 2‖ ∈ I} →
        q ∈ permutedShellSet {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ J} →
        p 2 = q 2 → (total p).2 = (total q).2 →
        (firstTwo p ∈ permutedShellSet U ∧ ‖p 2‖ ∈ I) ∧
          (firstTwo q ∈ permutedShellSet V ∧ ‖q 2‖ ∈ J) := by
  classical
  obtain ⟨η, hη, hdisj⟩ := (softLegs_disjoint h).exists_thickenings
    (h.1.image softLegs_continuous) (h.2.1.image softLegs_continuous).isClosed
  obtain ⟨a, ha, hU, hV, _⟩ := h.2.2
  let δ := min (a / 2) (η / 4)
  have hδ : 0 < δ := lt_min (half_pos ha) (by positivity)
  have hδa : δ < a := (min_le_left _ _).trans_lt (by linarith)
  have hδη : 2 * δ < η := by
    have hle : δ ≤ η / 4 := min_le_right _ _
    linarith
  refine ⟨δ, hδ, ?_⟩
  intro I J hI hJ p q hp hq hpq ht
  rcases hp with ⟨σ, hpU, hpI⟩
  rcases hq with ⟨τ, hqV, hqJ⟩
  have hpsoft : ‖p (σ 2)‖ ≤ δ := hI hpI
  have hqsoft : ‖q (τ 2)‖ ≤ δ := hJ hqJ
  have hpHard := softSpectator_hard_slot p σ (hU _ hpU).1
  have hqHard := softSpectator_hard_slot q τ (hV _ hqV).1

  have hfixed : σ 2 = 2 ∧ τ 2 = 2 := by
    by_cases hσ : σ 2 = 2
    · refine ⟨hσ, ?_⟩
      by_contra hτ
      obtain ⟨_, hHard, _, _⟩ := hqHard hτ
      rw [hσ, hpq] at hpsoft
      exact (not_le_of_gt hδa) (hHard.trans hpsoft)
    · exfalso
      obtain ⟨r, hpHard, hpt, hpr⟩ := hpHard hσ
      have hτ : τ 2 ≠ 2 := by
        intro he
        rw [he, ← hpq] at hqsoft
        exact (not_le_of_gt hδa) (hpHard.trans hqsoft)
      obtain ⟨s, _, hqt, hqs⟩ := hqHard hτ
      have hsum : r + p (σ 2) = s + q (τ 2) := by
        apply add_left_cancel (a := q 2)
        simpa only [hpq, add_assoc] using hpt.symm.trans (ht.trans hqt)
      have hdiff : r - s = q (τ 2) - p (σ 2) := by
        rw [sub_eq_sub_iff_add_eq_add]
        exact hsum.trans (add_comm _ _)
      have hdist : dist s r ≤ 2 * δ := by
        rw [dist_comm, dist_eq_norm, hdiff]
        exact (norm_sub_le _ _).trans (by linarith)
      let k : Shell 3 := ![p 2, r, 0]
      have hrad : 0 ≤ 2 * δ := by positivity
      have hnear {b t : Space3} (hb : b = p 2) (hr : dist t r ≤ 2 * δ) :
          dist (softLegs (![b, t] : Shell 2)) (softLegs k) ≤ 2 * δ := by
        apply softLegs_triple
        · change ‖(0 : Space3)‖ ≤ _
          rwa [norm_zero]
        · intro i
          fin_cases i
          · change dist b (p 2) ≤ _
            rwa [hb, dist_self]
          · exact hr
      have hpNear : softLegs k ∈ thickening η (softLegs '' U) := by
        refine mem_thickening_iff.mpr ⟨_, mem_image_of_mem _ hpU, ?_⟩
        rw [dist_comm, ← hpr]
        exact (hnear rfl (by simpa using hrad)).trans_lt hδη
      have hqNear : softLegs k ∈ thickening η (softLegs '' V) := by
        refine mem_thickening_iff.mpr ⟨_, mem_image_of_mem _ hqV, ?_⟩
        rw [dist_comm, ← hqs]
        exact (hnear hpq.symm hdist).trans_lt hδη
      exact Set.disjoint_left.mp hdisj hpNear hqNear

  obtain ⟨σ', hσ'⟩ := firstTwo_comp_of_fixes_last p σ hfixed.1
  obtain ⟨τ', hτ'⟩ := firstTwo_comp_of_fixes_last q τ hfixed.2
  exact ⟨⟨⟨σ', hσ' ▸ hpU⟩, by simpa only [Function.comp_apply, hfixed.1] using hpI⟩,
         ⟨⟨τ', hτ' ▸ hqV⟩, by simpa only [Function.comp_apply, hfixed.2] using hqJ⟩⟩

end QG.Scalar.Scattering
