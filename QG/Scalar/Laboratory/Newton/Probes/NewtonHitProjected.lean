import QG.Scalar.Laboratory.Newton.Probes.NewtonHitContactAverage
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPhase
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitParity
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMate
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedEvents

/-! The physical Haar, signed symmetry and ordered energy projections
preserve single-letter contact in a radial momentum band. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition

open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private countSpectralPhase countSpectralPhase_continuous from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
open private wickVertexDyadic_signConjugate wickVertexDyadic_mateConjugate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {V : Set Space3} {n : ℕ} {M : Submodule ℂ (Op completedHilbert)}
  {T : Op completedHilbert}

private theorem hit_contact_action (hT : NewtonHitContact V n M T)
    (hM : M = newtonHitSpace V n ∨ M = ⊥) {Φ : Op completedHilbert ≃⋆+* Op completedHilbert}
    (h : NewtonHitAction V Φ) (hi : NewtonHitAction V Φ.symm) :
    NewtonHitContact V n M (Φ T) := by
  apply hT.action h hi
  rcases hM with hM | hM
  · subst M
    exact fun _ hX => h.space hX
  · subst M
    intro X hX
    rw [Submodule.mem_bot] at hX ⊢
    rw [hX, map_zero]

private theorem hit_phase_symm (A : Spectrum completedHilbert) (t : ℝ) :
    (countSpectralPhase A t).symm = countSpectralPhase A (-t) := by
  apply LinearIsometryEquiv.ext
  intro v
  change A.bounded (star (wave t)) v = A.bounded (wave (-t)) v
  rw [waveNeg]

set_option maxHeartbeats 1000000 in
private theorem hit_contact_count_average (hT : NewtonHitContact V n M T)
    (hM : M = newtonHitSpace V n ∨ M = ⊥)
    (hClosed : IsClosed (M : Set (Op completedHilbert)))
    (hSep : TopologicalSpace.IsSeparable (M : Set (Op completedHilbert)))
    (ħ : ℝ) (A : Spectrum completedHilbert)
    (hA : A = (completedSectors.fock ħ).energy ∨
      A = (relativeEntry_countSquareEnergy ħ).spectral completedSectors) (w : ℝ) :
    NewtonHitContact V n M (relativeEntry_countAverage A w T wickVertexPlateauWindow_integrable) := by
  let U (t : ℝ) := countSpectralPhase A (t/w)
  have hU (v : completedHilbert.E) : Continuous fun t => U t v :=
    (countSpectralPhase_continuous A v).comp (by fun_prop)
  have hInv (v : completedHilbert.E) : Continuous fun t => (U t).symm v := by
    simp only [U, hit_phase_symm]
    exact (countSpectralPhase_continuous A v).comp (by fun_prop)
  refine @NewtonHitContact.unitary_average ℝ _ _ _ volume V n M hClosed hSep U hU hInv T ?_
    wickVertexPlateauWindow wickVertexPlateauWindow_integrable _ ?_
  · intro t
    have h := newton_hit_phase_action V ħ (t/w) A hA
    have hi : NewtonHitAction V (U t).conjStarAlgEquiv.toStarRingEquiv.symm := by
      rw [← StarAlgEquiv.toStarRingEquiv_symm, LinearIsometryEquiv.symm_conjStarAlgEquiv]
      simp only [U, hit_phase_symm]
      exact newton_hit_phase_action V ħ (-(t/w)) A hA
    intro f hf hSupp
    exact hit_contact_action hT hM h hi hf hSupp
  · intro v
    rw [relativeEntry_countAverage_apply]
    simp only [U, hit_phase_symm, neg_div]
    rfl

set_option maxHeartbeats 1000000 in
private theorem hit_contact_physical_symmetry (hT : NewtonHitContact V n M T)
    (hM : M = newtonHitSpace V n ∨ M = ⊥)
    (hClosed : IsClosed (M : Set (Op completedHilbert)))
    (hSep : TopologicalSpace.IsSeparable (M : Set (Op completedHilbert)))
    (hV : ∀ p q : Space3, ‖p‖ = ‖q‖ → (p ∈ V ↔ q ∈ V)) :
    NewtonHitContact V n M (wickVertexDyadic_physicalSymmetry completedSectors T) := by
  let S := completedSectors
  let U := wickVertexDyadic_physicalRotation S
  let A := wickVertexDyadic_rotationAverage U (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S) T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  have hRot : NewtonHitContact V n M A := by
    refine NewtonHitContact.unitary_average (μ := rotationHaar) hClosed hSep U
      (wickVertexDyadic_physicalRotation_continuous S)
      (wickVertexDyadic_physicalRotation_inv_continuous S) T ?_
      (ψ := fun _ => (1 : ℂ)) (integrable_const _) ?_
    · intro g
      have hInv : (U g).symm = U g⁻¹ :=
        LinearIsometryEquiv.ext (wickVertexDyadic_physicalRotation_symm S g)
      have h := newton_hit_rotation_action V hV g
      have hi : NewtonHitAction V (U g).conjStarAlgEquiv.toStarRingEquiv.symm := by
        rw [← StarAlgEquiv.toStarRingEquiv_symm, LinearIsometryEquiv.symm_conjStarAlgEquiv, hInv]
        exact newton_hit_rotation_action V hV g⁻¹
      intro f hf hSupp
      exact hit_contact_action hT hM h hi hf hSupp
    · intro v
      change (∫ g, wickVertexDyadic_rotationOrbit U T v g ∂rotationHaar) =
        ∫ g, (1 : ℂ) • U g (T ((U g).symm v)) ∂rotationHaar
      simp only [one_smul, wickVertexDyadic_rotationOrbit]
  have hSignInv : S.sign.symm = S.sign := by
    apply LinearIsometryEquiv.ext
    intro v
    apply S.sign.injective
    rw [S.sign.apply_symm_apply, S.sign_sq]
  have hSign : NewtonHitContact V n M (wickVertexDyadic_signConjugate S A) := by
    have h := newton_hit_parity_action V
    have hi : NewtonHitAction V S.sign.conjStarAlgEquiv.toStarRingEquiv.symm := by
      rw [← StarAlgEquiv.toStarRingEquiv_symm, LinearIsometryEquiv.symm_conjStarAlgEquiv, hSignInv]
      exact h
    have he : S.sign.conjStarAlgEquiv A = wickVertexDyadic_signConjugate S A := by
      apply ContinuousLinearMap.ext
      intro v
      change S.sign (A (S.sign.symm v)) = S.sign (A (S.sign v))
      rw [hSignInv]
    rw [← he]
    intro f hf hSupp
    exact hit_contact_action hRot hM h hi hf hSupp
  have hB : NewtonHitContact V n M B := by
    intro f hf hSupp
    exact NewtonHitContact.smul (NewtonHitContact.add hRot hSign) _ hf hSupp
  have hMate : NewtonHitContact V n M (wickVertexDyadic_mateConjugate S B) := by
    rw [← newtonHitMate_eq]
    have h := newton_hit_mate_action V hV
    intro f hf hSupp
    exact hit_contact_action hB hM h (by rw [newtonHitMate_symm]; exact h) hf hSupp
  change NewtonHitContact V n M ((2⁻¹ : ℂ) • (B - wickVertexDyadic_mateConjugate S B))
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (wickVertexDyadic_mateConjugate S B)]
  intro f hf hSupp
  exact NewtonHitContact.smul (NewtonHitContact.add hB (NewtonHitContact.smul hMate (-1))) _ hf hSupp

set_option maxHeartbeats 1000000 in
/-- The actual physical shell projection preserves the contact space,
including the zero contact of a disjoint shell. -/
theorem NewtonHitContact.projected (hT : NewtonHitContact V n M T)
    (hM : M = newtonHitSpace V n ∨ M = ⊥)
    (hV : ∀ p q : Space3, ‖p‖ = ‖q‖ → (p ∈ V ↔ q ∈ V))
    (ħ wE wSq : ℝ) :
    NewtonHitContact V n M (wickVertexDyadic_projectedShell completedSectors ħ wE wSq T) := by
  have hClosed : IsClosed (M : Set (Op completedHilbert)) := by
    rcases hM with hM | hM
    · rw [hM]; exact newtonHitSpace_closed V n
    · rw [hM]; exact isClosed_singleton
  have hSep : TopologicalSpace.IsSeparable (M : Set (Op completedHilbert)) := by
    rcases hM with hM | hM
    · rw [hM]; exact newton_hit_space_separable V n
    · rw [hM]; exact (countable_singleton _).isSeparable
  unfold wickVertexDyadic_projectedShell relativeEntry_countOrderedAverages
  apply hit_contact_count_average _ hM hClosed hSep ħ _ (Or.inr rfl)
  apply hit_contact_count_average _ hM hClosed hSep ħ _ (Or.inl rfl)
  exact hit_contact_physical_symmetry hT hM hClosed hSep hV

end QG.Scalar.Laboratory
