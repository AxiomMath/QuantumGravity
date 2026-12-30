import QG.Scalar.Integration.SlowRows.RegisteredSlowContactPrefix
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationEvents

/-! Total-count bounds and vacuum annihilation of the contact prefix. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering ContinuousLinearMap
open private slow_particleCut_count slow_outerRow_count from QG.Scalar.Integration.SlowRows.RegisteredSlowContactPrefix
open private countOuterRow from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem slow_contact_prefix_count_blocks {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    (T X : Op H) {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N) (L : ℕ)
    (hRead : ∀ u v : H.E, ⟪u, X v⟫_ℂ =
      slowContactForm S ħ T C a d (particleCut S L u) (particleCut S L v))
    (hShift : ∀ n v, orderedCount S (n+3) (X (orderedCount S n v)) = X (orderedCount S n v)) :
    (∀ n m v, ¬ (n = m+3 ∧ 0 < m) → orderedCount S n (X (orderedCount S m v)) = 0) ∧
    (∀ n m v, ¬ (m = n+3 ∧ 0 < n) → orderedCount S n (X.adjoint (orderedCount S m v)) = 0) := by
  have hZero (v : H.E) : X (orderedCount S 0 v) = 0 := by
    apply ext_inner_left ℂ
    intro u
    have hRow (m : ℕ) (b : Space3) : countOuterRow S m (C.amplitude d) (orderedCount S 0 v) b = 0 :=
      (slow_outerRow_count S m 0 (C.amplitude d) v b).trans (ite_eq_right (by omega))
    rw [hRead, (slow_particleCut_count S L 0 v).2, ite_eq_left (Nat.zero_le L)]
    simp only [slowContactForm, hRow, map_zero, inner_zero_right, integral_zero, tsum_zero, zero_div]
  have hUp (n m : ℕ) (v : H.E) (hmn : ¬ (n = m+3 ∧ 0 < m)) :
      orderedCount S n (X (orderedCount S m v)) = 0 := by
    by_cases hm : m = 0
    · rw [hm, hZero, map_zero]
    · have hne : n ≠ m+3 := fun h => hmn ⟨h, Nat.pos_of_ne_zero hm⟩
      rw [← hShift m v, orderedCount_count, ite_eq_right hne]
  refine ⟨hUp, fun n m v hmn => ?_⟩
  apply ext_inner_left ℂ
  intro u
  rw [← (orderedCount S n).adjoint_inner_left, orderedCount_adjoint, X.adjoint_inner_right,
    inner_zero_right]
  calc
    _ = ⟪orderedCount S m (X (orderedCount S n u)), v⟫_ℂ := by
      simpa only [orderedCount_adjoint] using
        (orderedCount S m).adjoint_inner_right (X (orderedCount S n u)) v
    _ = 0 := by rw [hUp m n u hmn, inner_zero_left]

private theorem slow_contact_low_of_blocks {H : Hilbert} (S : Sectors H) (A : Op H)
    (hBlock : ∀ n m v, m+3 < n ∨ n = 0 ∨ m = 0 →
      orderedCount S n (A (orderedCount S m v)) = 0) :
    (∀ r u, u ∈ orderedLow S r → A u ∈ orderedLow S (r+3)) ∧
    A S.vac = 0 ∧ (∀ u, orderedCount S 0 (A u) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r u hu n hn
    rw [← orderedLow_sum S hu, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    have hmr := Finset.mem_range_succ_iff.mp hm
    exact hBlock n m u (by omega)
  · have hVac : orderedCount S 0 S.vac = S.vac := by
      rw [← orderedPower_zero S 0]
      exact orderedCount_power S 0 0
    have hz : HasSum (fun n : ℕ => orderedCount S n (A S.vac)) 0 := by
      refine hasSum_zero.congr_fun fun n => ?_
      rw [← hVac]
      exact hBlock n 0 S.vac (by omega)
    exact (wickVertexDyadic_numberSector_sum S _).unique hz
  · intro u
    let B := (orderedCount S 0).comp A
    have hs := B.hasSum (wickVertexDyadic_numberSector_sum S u)
    have hz : HasSum (fun m : ℕ => B (orderedCount S m u)) 0 := by
      refine hasSum_zero.congr_fun fun m => ?_
      exact hBlock 0 m u (by omega)
    exact hs.unique hz

/-- The upward contact and its adjoint both preserve the enlarged count
prefix and annihilate the vacuum in both orientations. -/
theorem slow_contact_prefix_low {H : Hilbert} (S : Sectors H) (ħ : ℝ) (T X : Op H)
    {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N) (L : ℕ)
    (hRead : ∀ u v : H.E, ⟪u, X v⟫_ℂ =
      slowContactForm S ħ T C a d (particleCut S L u) (particleCut S L v))
    (hShift : ∀ n v, orderedCount S (n+3) (X (orderedCount S n v)) = X (orderedCount S n v)) :
    ((∀ r u, u ∈ orderedLow S r → X u ∈ orderedLow S (r+3)) ∧
      X S.vac = 0 ∧ (∀ u, orderedCount S 0 (X u) = 0)) ∧
    ((∀ r u, u ∈ orderedLow S r → X.adjoint u ∈ orderedLow S (r+3)) ∧
      X.adjoint S.vac = 0 ∧ (∀ u, orderedCount S 0 (X.adjoint u) = 0)) := by
  obtain ⟨hUp, hDown⟩ := slow_contact_prefix_count_blocks S ħ T X C a d L hRead hShift
  exact ⟨slow_contact_low_of_blocks S X (fun n m v h => hUp n m v (by omega)),
    slow_contact_low_of_blocks S X.adjoint (fun n m v h => hDown n m v (by omega))⟩

/-- The physical Haar, sign and mate projection preserves the upper count
bound and both vacuum exclusions of a bounded operator. -/
theorem slow_contact_prefix_symmetry_low {H : Hilbert} (S : Sectors H) (A : Op H)
    (hLow : ∀ r u, u ∈ orderedLow S r → A u ∈ orderedLow S (r+3))
    (hVac : A S.vac = 0) (hCountZero : ∀ u, orderedCount S 0 (A u) = 0) :
    let B := wickVertexDyadic_physicalSymmetry S A
    (∀ r u, u ∈ orderedLow S r → B u ∈ orderedLow S (r+3)) ∧
    B S.vac = 0 ∧ (∀ u, orderedCount S 0 (B u) = 0) := by
  intro B
  have hCount (m : ℕ) (w : H.E) : orderedCount S m w ∈ orderedLow S m := by
    apply orderedLow_of_count S le_rfl
    rw [orderedCount_count, ite_eq_left rfl]
  have hVacBlock (w : H.E) : A (orderedCount S 0 w) = 0 := by
    have he : A (orderedCount S 0 w) = (0 : Op H) (orderedCount S 0 w) := by
      apply orderedLow_ext S A 0 ?_ (hCount 0 w)
      intro k hk u
      have hk' : k = 0 := by omega
      rw [hk', orderedPower_zero, hVac, zero_apply]
    exact he.trans (zero_apply _)
  apply slow_contact_low_of_blocks S B
  intro n m v hnm
  have hZero : (orderedCount S n).comp (A.comp (orderedCount S m)) = 0 := by
    ext w : 1
    change orderedCount S n (A (orderedCount S m w)) = 0
    rcases hnm with hBound | rfl | rfl
    · exact hLow m _ (hCount m w) n hBound
    · exact hCountZero _
    · rw [hVacBlock, map_zero]
  have hSym : (orderedCount S n).comp (B.comp (orderedCount S m)) = 0 :=
    wickVertexDyadic_physicalSymmetry_radialBlock S ShellObservable.number
      (measurableSet_singleton (n : ℝ)) (fun _ _ _ _ => Iff.rfl)
      ShellObservable.number (measurableSet_singleton (m : ℝ)) (fun _ _ _ _ => Iff.rfl) _ hZero
  exact DFunLike.congr_fun hSym v

end QG.Scalar.Integration.RegisteredSplitting
