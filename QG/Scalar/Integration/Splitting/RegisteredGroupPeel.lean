import QG.Scalar.Scattering.Products.FieldBlockTransport

/-! Separating one positive spatial group from the remaining phase partition. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering
open private fieldOverlap_eq from QG.Scalar.Scattering.Products.FieldBlockTransportAssembly

set_option autoImplicit false

/-- An ordered relabelling puts one nonempty group last. Its phase then
depends only on the spatial momentum of that group. -/
theorem groupPeel (c : Constants) {k g : ℕ} {π : SignedPhasePartition k}
    (h : FieldBlocks (g + 1) π) :
    ∃ (a b : ℕ) (e : Fin (a + b) ≃ Fin k) (ρ : SignedPhasePartition a),
      0 < b ∧ FieldBlocks g ρ ∧ ∀ (q : Shell a) (z : Shell b),
        signedPhaseEnergy c π (Fin.append q z ∘ e.symm) =
          signedPhaseEnergy c ρ q + ‖(freeTotal c.hbar z).2‖ := by
  have hπ : 0 < π.card := by rw [h.2.2]; omega
  obtain ⟨X, hX⟩ := Finset.card_pos.mp hπ
  let a := Fintype.card {i : Fin k // i ∉ X.1}
  let b := Fintype.card {i : Fin k // i ∈ X.1}
  let leftEquiv : Fin a ≃ {i : Fin k // i ∉ X.1} := (Fintype.equivFin _).symm
  let rightEquiv : Fin b ≃ {i : Fin k // i ∈ X.1} := (Fintype.equivFin _).symm
  let left : Fin a ↪ Fin k :=
    ⟨fun i => (leftEquiv i).val, fun _ _ hi => leftEquiv.injective (Subtype.ext hi)⟩
  let right : Fin b ↪ Fin k :=
    ⟨fun i => (rightEquiv i).val, fun _ _ hi => rightEquiv.injective (Subtype.ext hi)⟩
  let e : Fin (a + b) ≃ Fin k := finSumFinEquiv.symm.trans
    ((leftEquiv.sumCongr rightEquiv).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl fun i : Fin k => i ∈ X.1)))
  have eLeft (i : Fin a) : e (i.castAdd b) = left i := by
    change e (finSumFinEquiv (.inl i)) = (leftEquiv i).val
    simp [e]
  have eRight (i : Fin b) : e (i.natAdd a) = right i := by
    change e (finSumFinEquiv (.inr i)) = (rightEquiv i).val
    simp [e]
  have hright : Finset.univ.map right = X.1 := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact (rightEquiv j).property
    · intro hi
      obtain ⟨j, hj⟩ := rightEquiv.surjective ⟨i, hi⟩
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩
  have hb : 0 < b := by
    obtain ⟨i, hi⟩ := h.1.1 X hX
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  let pull (Y : Finset (Fin k) × Bool) : Finset (Fin a) × Bool :=
    (Finset.univ.filter fun i => left i ∈ Y.1, Y.2)
  let ρ : SignedPhasePartition a := (π.erase X).image pull
  have hPull {Y : Finset (Fin k) × Bool} (hY : Y ∈ π.erase X) :
      (pull Y).1.map left = Y.1 := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      obtain ⟨hne, hYπ⟩ := Finset.mem_erase.mp hY
      have hiX : i ∉ X.1 := fun hix => hne (fieldOverlap_eq h hYπ hX hi hix)
      obtain ⟨j, hj⟩ := leftEquiv.surjective ⟨i, hiX⟩
      have hji : left j = i := congrArg Subtype.val hj
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.symm ▸ hi⟩, hji⟩
  have hInjective : Set.InjOn pull (↑(π.erase X) : Set (Finset (Fin k) × Bool)) := by
    intro Y hY Z hZ hYZ
    refine Prod.ext ?_ (congrArg (Prod.snd : Finset (Fin a) × Bool → Bool) hYZ)
    rw [← hPull hY, ← hPull hZ, hYZ]
  have hρ : FieldBlocks g ρ := by
    have hSign (Y) (hY : Y ∈ ρ) : Y.2 = false := by
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
      exact h.2.1 B (Finset.mem_erase.mp hB).2
    refine ⟨⟨?_, ?_, ?_⟩, hSign, ?_⟩
    · intro Y hY
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
      obtain ⟨i, hi⟩ := h.1.1 B (Finset.mem_erase.mp hB).2
      rw [← hPull hB] at hi
      obtain ⟨j, hj, _⟩ := Finset.mem_map.mp hi
      exact ⟨j, hj⟩
    · intro i
      obtain ⟨B, hB, hUnique⟩ := h.1.2.1 (left i)
      have hRemain : B ∈ π.erase X := by
        refine Finset.mem_erase.mpr ⟨fun hEq => (leftEquiv i).property (hEq ▸ hB.2), hB.1⟩
      refine ⟨pull B, ⟨Finset.mem_image_of_mem pull hRemain, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.2⟩
      · rintro Y ⟨hY, hi⟩
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hY
        exact congrArg pull (hUnique D ⟨(Finset.mem_erase.mp hD).2, (Finset.mem_filter.mp hi).2⟩)
    · have hEmpty : ρ.filter (fun Y => Y.2) = ∅ :=
        Finset.filter_false_of_mem fun Y hY => by simp [hSign Y hY]
      simp only [hEmpty, Finset.card_empty, Nat.zero_le]
    · change ((π.erase X).image pull).card = g
      rw [Finset.card_image_of_injOn hInjective, Finset.card_erase_of_mem hX, h.2.2]
      omega
  refine ⟨a, b, e, ρ, hb, hρ, ?_⟩
  intro q z
  let w : Shell k := Fin.append q z ∘ e.symm
  have hleft (i : Fin a) : w (left i) = q i := by
    change Fin.append q z (e.symm (left i)) = _
    rw [← eLeft i, e.symm_apply_apply, Fin.append_left]
  have hrightValue (i : Fin b) : w (right i) = z i := by
    change Fin.append q z (e.symm (right i)) = _
    rw [← eRight i, e.symm_apply_apply, Fin.append_right]
  let weight (Y : Finset (Fin k) × Bool) :=
    (if Y.2 then (-1 : ℝ) else 1) * ‖∑ i ∈ Y.1, c.hbar • w i‖
  have hRest : (∑ Y ∈ π.erase X, weight Y) = signedPhaseEnergy c ρ q := by
    change (∑ Y ∈ π.erase X, weight Y) =
      ∑ Y ∈ (π.erase X).image pull, (if Y.2 then (-1 : ℝ) else 1) * ‖∑ i ∈ Y.1, c.hbar • q i‖
    rw [Finset.sum_image hInjective]
    refine Finset.sum_congr rfl fun Y hY => ?_
    change (if Y.2 then (-1 : ℝ) else 1) * ‖∑ i ∈ Y.1, c.hbar • w i‖ =
      (if Y.2 then (-1 : ℝ) else 1) * ‖∑ i ∈ (pull Y).1, c.hbar • q i‖
    rw [← hPull hY, Finset.sum_map]
    simp only [hleft]
  have hBlock : weight X = ‖(freeTotal c.hbar z).2‖ := by
    simp only [weight, h.2.1 X hX, Bool.false_eq_true, ite_false, one_mul]
    rw [← hright, Finset.sum_map, Boson.freeTotal_space]
    simp only [hrightValue]
  calc
    signedPhaseEnergy c π w = (∑ Y ∈ π.erase X, weight Y) + weight X :=
      (Finset.sum_erase_add π weight hX).symm
    _ = _ := by rw [hRest, hBlock]


end QG.Scalar.Integration.RegisteredSplitting
