import QG.Scalar.Scattering.Collision.Occupation.AddedMarkCoarea
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkRelabel
import QG.Scalar.Scattering.Collision.Occupation.Relabel

/-! Cyclic labels transfer the exact added-mark coarea bound to every
distinguished tensor slot. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

theorem markedWindow_output_permute (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (τ : Equiv.Perm (Fin 3)) (l : Fin 3) :
    markedWindow A c p (q ∘ τ) l = markedWindow A c p q (τ l) := by
  unfold markedWindow
  dsimp only [Function.comp_apply]
  congr 1
  refine Finset.prod_equiv τ (fun j => ?_) (fun _ _ => rfl)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun h he => h (τ.injective he), fun h he => h (congrArg τ he)⟩

theorem addedMarkSlot_output_permute (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (τ : Equiv.Perm (Fin 3)) (l : Fin 3) (i : Spins 2) (j : Spins 3) :
    addedMarkSlot A c p (q ∘ τ) l i (j ∘ τ) = addedMarkSlot A c p q (τ l) i j := by
  have htree : treeEntry c p (q ∘ τ) i (j ∘ τ) = treeEntry c p q i j :=
    treeEntry_permutation c 2 3 (Equiv.refl _) τ p q i j
  have hscalar : (∀ b ≠ l, j (τ b) = sc) ↔ (∀ b ≠ τ l, j b = sc) := by
    constructor
    · intro h b hb
      have hne : τ.symm b ≠ l := by
        intro he
        apply hb
        rw [← he, τ.apply_symm_apply]
      simpa only [τ.apply_symm_apply] using h (τ.symm b) hne
    · intro h b hb
      exact h (τ b) (fun he => hb (τ.injective he))
  simp only [addedMarkSlot, Function.comp_apply, markedWindow_output_permute, htree, hscalar]

/-- The common-total formula is exact for every distinguished tensor slot
with the corresponding outgoing spin relabeling. -/
theorem lintegral_addedMark_at_slot_on_total_set (A : CollisionData) (c : Constants)
    (a : Fin 3) {S : Set Four} (hS : MeasurableSet S) (hSF : S ⊆ futureCone)
    (i : Spins 2) (j : Spins 3) :
    (∫⁻ z in pairTripleBranchAt a ∩ (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S,
      ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 a i j‖^2) ∂conservingMeasure 2 3) =
      ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) *
        ∫⁻ P in S, addedMarkComponentSquare A c P i (j ∘ markedOutputPermutation a) := by
  let τ := markedOutputPermutation a
  let e (z : Shell 2 × Shell 3) := (z.1, z.2 ∘ τ)
  let U := (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S
  let f := fun z : Shell 2 × Shell 3 => ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 2 i (j ∘ τ)‖^2)
  have he : MeasurePreserving e (conservingMeasure 2 3) (conservingMeasure 2 3) :=
    conservation_permute_preserving (conservingMeasure_spec 2 3) (Equiv.refl _) τ
  have hU : MeasurableSet U := by
    have ht : Measurable (fun z : Shell 2 × Shell 3 => total z.1) := by
      unfold total nullVec
      fun_prop
    exact ht hS
  have hf : Measurable f :=
    ((measurable_addedMarkSlot A c 2 i (j ∘ τ)).norm.pow_const 2).ennreal_ofReal
  have heU : e ⁻¹' (pairTripleBranch ∩ U) = pairTripleBranchAt a ∩ U := rfl
  have hfe (z : Shell 2 × Shell 3) : (f ∘ e) z = ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 a i j‖^2) := by
    simp only [f, e, Function.comp_apply, addedMarkSlot_output_permute, τ, markedOutputPermutation_two]
  calc
    _ = ∫⁻ z in e ⁻¹' (pairTripleBranch ∩ U), (f ∘ e) z ∂conservingMeasure 2 3 := by
      rw [heU]
      exact lintegral_congr fun z => (hfe z).symm
    _ = ∫⁻ z in pairTripleBranch ∩ U, f z ∂conservingMeasure 2 3 :=
      he.setLIntegral_comp_preimage (isOpen_pairTripleBranch.measurableSet.inter hU) hf
    _ = _ := lintegral_addedMark_on_total_set A c hS hSF i (j ∘ τ)

/-- The same squared Hilbert–Schmidt majorant holds for every marked slot,
with no change of the constants or the coarea normalization. -/
theorem exists_lintegral_addedMark_all_slots_on_total_set_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (S : Set Four),
      A.Rs ≤ 1/2 → MeasurableSet S → S ⊆ futureCone →
      (∀ P ∈ S, c.vertex * invariantMass P < 1) →
      ∀ (a : Fin 3) (i : Spins 2) (j : Spins 3),
      (∫⁻ z in pairTripleBranchAt a ∩ (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S,
        ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 a i j‖^2) ∂conservingMeasure 2 3) ≤
        ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) *
          ∫⁻ P in S, let m := invariantMass P
                     let z := c.vertex * m
                     addedMarkSquareBound (C * m^3 * (1 + Real.log (1/z))^b) z := by
  obtain ⟨C, hC, b, h⟩ := exists_addedMarkComponentSquare_bound c
  refine ⟨C, hC, b, ?_⟩
  intro A S hA hS hSF hz a i j
  rw [lintegral_addedMark_at_slot_on_total_set A c a hS hSF i j]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with P hP
  exact h A P i (j ∘ markedOutputPermutation a) hA (hSF hP) (hz P hP)

end QG.Scalar.Scattering
