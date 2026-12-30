import QG.Scalar.Scattering.LowerClock.LowerClockBandSections
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkCoarea

/-! Measurability of every actual angular and ordinary lower-clock block. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

theorem measurable_lowerClock_originalDistance (a : Fin 3) :
    Measurable (fun z : Shell 2 × Shell 3 => originalDistance z.1 z.2 a) := by
  unfold originalDistance originalCos unitDirection rest boostTo total nullVec invariantMass minkowski
  dsimp only
  fun_prop

theorem measurable_lowerClock_hardDistance (a : Fin 3) :
    Measurable (fun z : Shell 2 × Shell 3 => hardDistance z.1 z.2 a) := by
  apply measurable_of_Iio
  intro x
  have h (i : Fin 2 × Fin 3) :
      Measurable (fun z : Shell 2 × Shell 3 => 2 * hardGap z.1 z.2 i.1 i.2) := by
    unfold hardGap commonDirection unitDirection rest boostTo total nullVec invariantMass minkowski
    dsimp only
    fun_prop
  have hset : (fun z : Shell 2 × Shell 3 => hardDistance z.1 z.2 a) ⁻¹' Iio x =
      ⋃ i : Fin 2 × Fin 3, ⋃ _ : i ∈ hardPairs a,
        {z : Shell 2 × Shell 3 | 2 * hardGap z.1 z.2 i.1 i.2 < x} := by
    ext z
    simp only [mem_preimage, mem_Iio, hardDistance, Finset.inf'_lt_iff, mem_iUnion, mem_ofPred_eq,
      exists_prop]
  rw [hset]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (h i) measurable_const

private theorem measurable_lowerClock_markEntry (A : CollisionData) (c : Constants)
    (o : Bool) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 => markEntry A c o z.1 z.2 i j a) := by
  classical
  cases o
  · have he (p : Shell 2) (q : Shell 3) :
        markEntry A c false p q i j a = addedMarkSlot A c p q a i j := by
      unfold markEntry addedMarkSlot
      cases j a <;> rfl
    simp only [he]
    exact measurable_addedMarkSlot A c a i j
  · unfold markEntry
    cases j a with
    | inr => exact measurable_const
    | inl b =>
      obtain ⟨u, v⟩ := b
      change Measurable (fun z : Shell 2 × Shell 3 =>
        if allScalar i ∧ (∀ b, b ≠ a → j b = sc) then
          (originalMark A c z.1 z.2 a u v : ℂ) else 0)
      by_cases hs : allScalar i ∧ (∀ b, b ≠ a → j b = sc)
      · simp only [ite_eq_left hs]
        exact Complex.continuous_ofReal.measurable.comp (measurable_originalMark A c a u v)
      · simp only [ite_eq_right hs]
        exact measurable_const

private theorem measurable_lowerClock_weightedMark (d : Data) (A : CollisionData) (c : Constants)
    (o : Bool) (k : ℕ) (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 => weightedMark A c o (d.angular k) z.1 z.2 i j) := by
  refine Finset.measurable_sum _ fun a _ => ?_
  have hd : Measurable (fun z : Shell 2 × Shell 3 => markDistance o z.1 z.2 a) := by
    cases o
    · exact measurable_lowerClock_hardDistance a
    · exact measurable_lowerClock_originalDistance a
  exact (Complex.continuous_ofReal.measurable.comp ((d.smooth k 0).continuous.measurable.comp hd)).mul
    (measurable_lowerClock_markEntry A c o a i j)

private theorem measurable_lowerClock_originalLaw (d : Data) (A : CollisionData) (c : Constants)
    (k r s : ℕ) (i : Spins (r+2)) (j : Spins (s+2)) :
    Measurable (fun z : Shell (r+2) × Shell (s+2) =>
      originalLaw A c (d.angular k) (r+2) (s+2) z.1 z.2 i j) := by
  rcases r with _ | _ | r <;> rcases s with _ | _ | s <;>
    first | (change Measurable (fun _ => (0 : ℂ)); exact measurable_const) | skip
  · have hd : Measurable (fun z : Shell 2 × Shell 2 => pairDistance z.1 z.2 i j) :=
      measurable_const.sub ((measurable_pairCos i j).pow_const 2)
    change Measurable (fun z : Shell 2 × Shell 2 =>
      (d.angular k (pairDistance z.1 z.2 i j) : ℂ) * pairKernel A c true z.1 z.2 i j)
    exact (Complex.continuous_ofReal.measurable.comp
      ((d.smooth k 0).continuous.measurable.comp hd)).mul (measurable_pairKernel A c true i j)
  · change Measurable (fun z : Shell 2 × Shell 3 => weightedMark A c true (d.angular k) z.1 z.2 i j)
    exact measurable_lowerClock_weightedMark d A c true k i j
  · change Measurable (fun z : Shell 3 × Shell 2 =>
      conj (weightedMark A c true (d.angular k) z.2 z.1 j i))
    have hs : Measurable (Prod.swap : Shell 3 × Shell 2 → Shell 2 × Shell 3) := measurable_swap
    have hc := Complex.continuous_conj.measurable.comp
      ((measurable_lowerClock_weightedMark d A c true k j i).comp hs)
    simpa only [Function.comp_def, Prod.swap] using hc

private theorem measurable_lowerClock_otherLaw (d : Data) (A : CollisionData) (c : Constants)
    (k r s : ℕ) (i : Spins (r+2)) (j : Spins (s+2)) :
    Measurable (fun z : Shell (r+2) × Shell (s+2) =>
      otherLaw A c (d.angular k) (r+2) (s+2) z.1 z.2 i j) := by
  rcases r with _ | _ | r <;> rcases s with _ | _ | s <;>
    first | (change Measurable (fun _ => (0 : ℂ)); exact measurable_const) | skip
  · change Measurable (fun z : Shell 2 × Shell 3 => weightedMark A c false (d.angular k) z.1 z.2 i j)
    exact measurable_lowerClock_weightedMark d A c false k i j
  · change Measurable (fun z : Shell 3 × Shell 2 =>
      conj (weightedMark A c false (d.angular k) z.2 z.1 j i))
    have hs : Measurable (Prod.swap : Shell 3 × Shell 2 → Shell 2 × Shell 3) := measurable_swap
    have hc := Complex.continuous_conj.measurable.comp
      ((measurable_lowerClock_weightedMark d A c false k j i).comp hs)
    simpa only [Function.comp_def, Prod.swap] using hc

/-- All arities and both marked orientations use the canonical measurable
kernel, without altering the angular partition or removing any entries. -/
theorem measurable_lowerClock_block (d : Data) (A : CollisionData) (c : Constants)
    (k r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (i : Spins r) (j : Spins s) :
    Measurable (fun z : Shell r × Shell s => ActiveBands.block d A c k r s z.1 z.2 i j) := by
  cases k with
  | zero =>
    by_cases h : 5 ≤ r+s
    · simpa only [ActiveBands.block, ordinary, h, ↓reduceIte] using measurable_ordinaryBlock A c i j
    · simp only [ActiveBands.block, ordinary, h, ↓reduceIte]
      exact measurable_const
  | succ k =>
    obtain ⟨r, rfl⟩ : ∃ n, r = n + 2 := ⟨r-2, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ n, s = n + 2 := ⟨s-2, by omega⟩
    change Measurable (fun z : Shell (r+2) × Shell (s+2) =>
      (if k % 2 = 0 then originalLaw A c (d.angular (k/2)) else otherLaw A c (d.angular (k/2)))
        (r+2) (s+2) z.1 z.2 i j)
    by_cases h : k % 2 = 0
    · rw [ite_eq_left h]
      exact measurable_lowerClock_originalLaw d A c (k/2) r s i j
    · rw [ite_eq_right h]
      exact measurable_lowerClock_otherLaw d A c (k/2) r s i j

end QG.Scalar.Scattering
