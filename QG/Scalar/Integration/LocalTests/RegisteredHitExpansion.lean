import QG.Scalar.Integration.LocalTests.RegisteredHitLabels

/-! Expanding labelled factors in the finite mode list and its orthogonal complement. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open private toShell_preserving from QG.Canonical.RadialDelay

set_option autoImplicit false

private theorem hitProduct_update_ae {n : ℕ} (f : Fin n → HitLeg) (i : Fin n)
    (u : HitLeg) (s : Spins n) :
    ⇑(hitProduct (Function.update f i u) s) =ᵐ[volume]
      fun z => u (s i) (positionLeg z i) *
        ∏ j ∈ Finset.univ.erase i, f j (s j) (positionLeg z j) := by
  filter_upwards [hitProduct_ae (Function.update f i u) s] with z hz
  have hUpdate : (fun j => Function.update f i u j (s j) (positionLeg z j)) =
      Function.update (fun j => f j (s j) (positionLeg z j)) i (u (s i) (positionLeg z i)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
  rw [hz, hUpdate, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]

private theorem hitPositionLeg_quasiMeasurePreserving {n : ℕ} (i : Fin n) :
    Measure.QuasiMeasurePreserving (fun z : Position n => positionLeg z i) volume volume :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) i).comp
    (toShell_preserving n).quasiMeasurePreserving

private def hitProductSlot {n : ℕ} (f : Fin n → HitLeg) (i : Fin n) : HitLeg →ₗ[ℂ] HitTuple n where
  toFun u := hitProduct (Function.update f i u)
  map_add' u v := by
    apply PiLp.ext
    intro s
    rw [PiLp.add_apply]
    apply Lp.ext
    have hIn : ∀ᵐ z : Position n ∂volume,
        (u (s i) + v (s i)) (positionLeg z i) =
          u (s i) (positionLeg z i) + v (s i) (positionLeg z i) :=
      (hitPositionLeg_quasiMeasurePreserving i).ae (Lp.coeFn_add (u (s i)) (v (s i)))
    filter_upwards [hitProduct_update_ae f i (u + v) s, hitProduct_update_ae f i u s,
      hitProduct_update_ae f i v s,
      Lp.coeFn_add (hitProduct (Function.update f i u) s) (hitProduct (Function.update f i v) s),
      hIn] with z huv hu hv hOut hIn
    rw [huv, hOut, Pi.add_apply, hu, hv, PiLp.add_apply, hIn, add_mul]
  map_smul' a u := by
    apply PiLp.ext
    intro s
    simp only [RingHom.id_apply, PiLp.smul_apply]
    apply Lp.ext
    have hIn : ∀ᵐ z : Position n ∂volume,
        (a • u (s i)) (positionLeg z i) = a • u (s i) (positionLeg z i) :=
      (hitPositionLeg_quasiMeasurePreserving i).ae (Lp.coeFn_smul a (u (s i)))
    filter_upwards [hitProduct_update_ae f i (a • u) s, hitProduct_update_ae f i u s,
      Lp.coeFn_smul a (hitProduct (Function.update f i u) s), hIn] with z hau hu hOut hIn
    rw [hau, hOut, Pi.smul_apply, hu, PiLp.smul_apply, hIn]
    simp only [smul_eq_mul, mul_assoc]

private theorem hitProduct_mem_of_spans {n : ℕ} (U : Fin n → Set HitLeg)
    (M : Submodule ℂ (HitTuple n))
    (hAtom : ∀ g : Fin n → HitLeg, (∀ i, g i ∈ U i) → hitProduct g ∈ M)
    (f : Fin n → HitLeg) (hf : ∀ i, f i ∈ Submodule.span ℂ (U i)) :
    hitProduct f ∈ M := by
  have hExpand (I : Finset (Fin n)) :
      ∀ g : Fin n → HitLeg, (∀ i ∈ I, g i ∈ Submodule.span ℂ (U i)) →
        (∀ i, i ∉ I → g i ∈ U i) → hitProduct g ∈ M := by
    induction I using Finset.induction_on with
    | empty =>
      intro g _ hg
      exact hAtom g (fun i => hg i (Finset.notMem_empty i))
    | @insert i I hi ih =>
      intro g hSpan hOutside
      have hSlot : Submodule.span ℂ (U i) ≤ M.comap (hitProductSlot g i) := by
        apply Submodule.span_le.mpr
        intro u hu
        change hitProduct (Function.update g i u) ∈ M
        apply ih
        · intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne hji]
          exact hSpan j (Finset.mem_insert_of_mem hj)
        · intro j hj
          by_cases hji : j = i
          · subst j
            rw [Function.update_self]
            exact hu
          · rw [Function.update_of_ne hji]
            exact hOutside j (fun h => (Finset.mem_insert.mp h).elim hji hj)
      have h := hSlot (hSpan i (Finset.mem_insert_self i I))
      change hitProduct (Function.update g i (g i)) ∈ M at h
      simpa only [Function.update_eq_self] using h
  exact hExpand Finset.univ f (fun i _ => hf i) (fun i hi => (hi (Finset.mem_univ i)).elim)

/-- A labelled product with sixteen factors in the mode span is in the
ordered occupation cut. The other factors are arbitrary. -/
theorem hitOccupied_product {n d : ℕ} {e : Fin d → HitLeg} (he : Orthonormal ℂ e)
    (f : Fin n → HitLeg) (A : Finset (Fin n)) (hA : A.card = 16)
    (hf : ∀ i ∈ A, f i ∈ Submodule.span ℂ (Set.range e)) :
    hitProduct f ∈ hitOccupied e n := by
  let O : Set HitLeg := {v | ∀ j, ⟪e j, v⟫_ℂ = 0}
  let U (i : Fin n) : Set HitLeg := if i ∈ A then Set.range e else Set.range e ∪ O
  refine hitProduct_mem_of_spans U (hitOccupied e n) ?_ f ?_
  · intro g hg
    have hChoice (i : Fin n) :
        ∃ a : Option (Fin d), HitFactor e a (g i) ∧ (i ∈ A → a.isSome) := by
      by_cases hi : i ∈ A
      · have hMode : g i ∈ Set.range e := by simpa only [U, ite_eq_left hi] using hg i
        obtain ⟨j, hj⟩ := hMode
        exact ⟨some j, hj.symm, fun _ => rfl⟩
      · have hMode : g i ∈ Set.range e ∪ O := by simpa only [U, ite_eq_right hi] using hg i
        rcases hMode with ⟨j, hj⟩ | hOrth
        · exact ⟨some j, hj.symm, fun _ => rfl⟩
        · exact ⟨none, hOrth, fun h => (hi h).elim⟩
    choose a hFactor hSelected using hChoice
    have hSub : A ⊆ hitSlots a := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSelected i hi⟩
    have hCard : 16 ≤ (hitSlots a).card := hA ▸ Finset.card_le_card hSub
    let l : HitLabel n d := ⟨a, hCard⟩
    have hMem : hitProduct g ∈ hitSummand e l :=
      Submodule.subset_span ⟨g, hFactor, rfl⟩
    exact Submodule.le_topologicalClosure _ ((le_iSup (hitSummand e) l) hMem)
  · intro i
    by_cases hi : i ∈ A
    · simpa only [U, ite_eq_left hi] using hf i hi
    · let p := ∑ j, ⟪e j, f i⟫_ℂ • e j
      have hp : p ∈ Submodule.span ℂ (U i) := by
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rw [show U i = Set.range e ∪ O from ite_eq_right hi]
        exact Or.inl (Set.mem_range_self j)
      have hRest : f i - p ∈ O := by
        intro j
        dsimp only [p]
        rw [inner_sub_right, he.inner_right_fintype, sub_self]
      have hSpan : f i - p ∈ Submodule.span ℂ (U i) := by
        apply Submodule.subset_span
        rw [show U i = Set.range e ∪ O from ite_eq_right hi]
        exact Or.inr hRest
      simpa only [sub_add_cancel] using Submodule.add_mem _ hSpan hp

end QG.Scalar.Integration.RegisteredNearby
