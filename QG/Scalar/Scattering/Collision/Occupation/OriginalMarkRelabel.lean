import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCartesianMarginals

/-! The spin conditions select at most one marked slot, and cyclic relabeling brings it to slot two. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- Cyclic labeling with the marked leg in the final slot. -/
def markedOutputPermutation (a : Fin 3) : Equiv.Perm (Fin 3) :=
  Equiv.addRight (a + 1)

@[simp] theorem markedOutputPermutation_two (a : Fin 3) : markedOutputPermutation a 2 = a := by
  fin_cases a <;> rfl

@[simp] theorem markedOutputPermutation_zero (a : Fin 3) : markedOutputPermutation a 0 = a + 1 := by
  fin_cases a <;> rfl

/-- Both the marked momentum and its designated first hard momentum are
preserved by the cyclic relabeling. -/
theorem originalMark_cyclic_slot (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis) :
    originalMark A c p (q ∘ markedOutputPermutation a) 2 i j =
      originalMark A c p q a i j := by
  unfold originalMark
  simp only [Function.comp_apply, markedOutputPermutation_two,
    show (2 : Fin 3) + 1 = 0 by decide, markedOutputPermutation_zero]

/-- The reference marked block entry is either zero or one actual marked
coefficient, selected by the scalar conditions on the remaining slots. -/
theorem marked_false_eq_zero_or_originalMark (A : CollisionData) (c : Constants)
    (i : Spins 2) (j : Spins 3) :
    (∀ p q, marked A c false p q i j = 0) ∨
      ∃ (a : Fin 3) (u v : Axis), ∀ p q,
        marked A c false p q i j = (originalMark A c p q a u v : ℂ) := by
  classical
  by_cases h : ∃ (a : Fin 3) (u v : Axis),
    j a = .inl (u, v) ∧ allScalar i ∧ ∀ b, b ≠ a → j b = sc
  · obtain ⟨a, u, v, hspin, hscalar, hrest⟩ := h
    right
    refine ⟨a, u, v, fun p q => ?_⟩
    unfold marked
    rw [Finset.sum_eq_single a]
    · rw [hspin]
      change (if allScalar i ∧ (∀ b, b ≠ a → j b = sc) then
          (originalMark A c p q a u v : ℂ) else _) = _
      exact ite_eq_left ⟨hscalar, hrest⟩
    · intro b hb hne
      rw [hrest b hne]
      rfl
    · simp
  · left
    intro p q
    unfold marked
    apply Finset.sum_eq_zero
    intro a _
    cases ha : j a with
    | inr x => rfl
    | inl x =>
      obtain ⟨u, v⟩ := x
      have hno : ¬(allScalar i ∧ ∀ b, b ≠ a → j b = sc) :=
        fun hn => h ⟨a, u, v, ha, hn⟩
      simp [hno]

/-- The asymmetric Young bound matches the two Cartesian marginal weights
without requiring a right marginal of the singular kernel. -/
theorem ae_originalMark_asymmetricYoung (A : CollisionData) (c : Constants) (i j : Axis)
    (u v : Shell 2 × Shell 3 → ℂ) :
    ∀ᵐ z ∂conservingMeasure 2 3,
      ENNReal.ofReal (|originalMark A c z.1 z.2 2 i j| * ‖u z‖ * ‖v z‖) ≤
        ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2) * ‖u z‖ₑ^2 +
          pairTripleBranch.indicator (fun z => ‖v z‖ₑ^2) z := by
  filter_upwards [ae_originalMark_eq_zero_off_pairTripleBranch A c i j] with z hz
  by_cases h : z ∈ pairTripleBranch
  · rw [indicator_of_mem h]
    let k := originalMark A c z.1 z.2 2 i j
    have hk : (|k| * ‖u z‖)^2 = k^2 * ‖u z‖^2 := by rw [mul_pow, sq_abs]
    have hY : |k| * ‖u z‖ * ‖v z‖ ≤ k^2 * ‖u z‖^2 + ‖v z‖^2 := by
      rw [← hk]
      nlinarith only [sq_nonneg (|k| * ‖u z‖ - ‖v z‖),
        mul_nonneg (mul_nonneg (abs_nonneg k) (norm_nonneg (u z))) (norm_nonneg (v z))]
    have hR := ENNReal.ofReal_le_ofReal hY
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (sq_nonneg k),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ofReal_norm] at hR
    exact hR
  · rw [hz h, indicator_of_notMem h]
    simp

/-- The right-hand chart for an arbitrary marked slot is the inverse image
of the slot-two chart under the conserving cyclic relabeling. -/
def pairTripleBranchAt (a : Fin 3) : Set (Shell 2 × Shell 3) :=
  (fun z : Shell 2 × Shell 3 => (z.1, z.2 ∘ markedOutputPermutation a)) ⁻¹' pairTripleBranch

theorem ae_originalMark_eq_zero_off_pairTripleBranchAt (A : CollisionData) (c : Constants)
    (a : Fin 3) (i j : Axis) :
    ∀ᵐ z ∂conservingMeasure 2 3,
      z ∉ pairTripleBranchAt a → originalMark A c z.1 z.2 a i j = 0 := by
  have h := conservation_permute_preserving (conservingMeasure_spec 2 3)
    (Equiv.refl (Fin 2)) (markedOutputPermutation a)
  filter_upwards [h.quasiMeasurePreserving.ae (ae_originalMark_eq_zero_off_pairTripleBranch A c i j)] with z hz hnot
  have he : (z.1 ∘ Equiv.refl (Fin 2)) = z.1 := rfl
  rw [he, originalMark_cyclic_slot] at hz
  exact hz hnot

end QG.Scalar.Scattering
