import QG.Scalar.Scattering.Products.FieldBlockTransportPatterns

/-! Phase transport across a row when there are no distinct active blocks
with a nonsingleton active group. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

open private fieldAssembleBlock fieldGlueBlocks fieldOverlap_eq fieldGlue_card fieldGlue_spectators
  fieldGlue_blocks fieldGlue_energy from QG.Scalar.Scattering.Products.FieldBlockTransportAssembly
open private fieldRightPart fieldAllRecover fieldSpectatorData fieldGlue_decompose fieldActiveOne
  fieldActiveOne_blocks fieldActiveOne_card fieldActiveOne_energy fieldSingletonEmbedding fieldSingleton_left
  fieldActiveSingletons fieldActiveSingletons_blocks fieldActiveSingletons_card fieldActiveSingletons_energy
  from QG.Scalar.Scattering.Products.FieldBlockTransportPatterns

private theorem fieldMember_positive {k g : ℕ} {p : SignedPhasePartition k} (hp : FieldBlocks g p)
    (X : Finset (Fin k) × Bool) (hX : X ∈ p) : (X.1, false) ∈ p := by
  rw [← hp.2.1 X hX]
  exact hX

/-- A single active group sees only spatial momentum. It therefore
transports through a row that can change the total energy. -/
theorem fieldOneTransport (c : Constants) {g a b n : ℕ} {p : SignedPhasePartition (2+a+n)}
    (hp : FieldBlocks g p) (X : Finset (Fin (2+a+n)) × Bool) (hX : X ∈ p)
    (hXall : ∀ j : Fin (2+a), j.castAdd n ∈ X.1) :
    ∃ p' : SignedPhasePartition (2+b+n), FieldBlocks g p' ∧ g < 2+b+n ∧
      ∀ (u : Shell (2+a)) (v : Shell (2+b)) (w : Shell n), (total u).2 = (total v).2 →
        signedPhaseEnergy c p (Fin.append (c.hbar⁻¹ • u) w) =
          signedPhaseEnergy c p' (Fin.append (c.hbar⁻¹ • v) w) := by
  let S := fieldSpectatorData (m := 2+a) (n := n) p
  let D := fieldRightPart (m := 2+a) (n := n) X.1
  have hXform : (fieldAssembleBlock (Finset.univ : Finset (Fin (2+a))) D, false) = X :=
    Prod.ext (fieldAllRecover X.1 hXall) (hp.2.1 X hX).symm
  have hEq : fieldGlueBlocks (fieldActiveOne (2+a) D) S = p := by
    refine fieldGlue_decompose hp fun Y => ?_
    constructor
    · intro hY
      have hy := Finset.mem_singleton.mp hY
      rw [hy, hXform]
      exact ⟨hX,⟨0,hXall 0⟩⟩
    · rintro ⟨hY,j,hj⟩
      exact Finset.mem_singleton.mpr ((fieldOverlap_eq hp hY hX hj (hXall j)).trans hXform.symm)
  have hOldAct := fieldActiveOne_blocks (2+a) (by omega) D
  have hNewAct := fieldActiveOne_blocks (2+b) (by omega) D
  have hOld : FieldBlocks g (fieldGlueBlocks (fieldActiveOne (2+a) D) S) := hEq.symm ▸ hp
  have hS := fieldGlue_spectators hOldAct hOld
  have hgEq : g = 1 + S.card := by
    rw [← hOld.2.2, fieldGlue_card hOldAct, fieldActiveOne_card]
  have hScard : 1 + S.card ≤ 1 + n := by
    simpa only [fieldActiveOne_card] using (fieldGlue_blocks (fieldActiveOne_blocks 1 (by decide) D) hS).le
  refine ⟨fieldGlueBlocks (fieldActiveOne (2+b) D) S, ?_, by omega, ?_⟩
  · rw [hgEq]
    simpa only [fieldActiveOne_card] using fieldGlue_blocks hNewAct hS
  · intro u v w h
    rw [← hEq, fieldGlue_energy c hOldAct, fieldGlue_energy c hNewAct,
      fieldActiveOne_energy, fieldActiveOne_energy, h]

/-- Either the active legs meet distinct blocks with a nonsingleton among
them, or the full phase transports across equality of the active totals. -/
theorem fieldBlockTransport (c : Constants) {g a b n : ℕ} {p : SignedPhasePartition (2+a+n)}
    (hp : FieldBlocks g p) (hg : 2 ≤ g) (hsp : g < 2+a+n) :
    (∃ (B C : Finset (Fin (2+a+n))) (i j : Fin (2+a)),
      (B,false) ∈ p ∧ (C,false) ∈ p ∧ B ≠ C ∧ i.castAdd n ∈ B ∧ j.castAdd n ∈ C ∧ 2 ≤ B.card) ∨
    ∃ (g' : ℕ) (p' : SignedPhasePartition (2+b+n)), FieldBlocks g' p' ∧ 2 ≤ g' ∧ g' < 2+b+n ∧
      ∀ (u : Shell (2+a)) (v : Shell (2+b)) (w : Shell n), total u = total v →
        signedPhaseEnergy c p (Fin.append (c.hbar⁻¹ • u) w) =
          signedPhaseEnergy c p' (Fin.append (c.hbar⁻¹ • v) w) := by
  by_cases hsep : ∃ (B C : Finset (Fin (2+a+n))) (i j : Fin (2+a)),
      (B,false) ∈ p ∧ (C,false) ∈ p ∧ B ≠ C ∧ i.castAdd n ∈ B ∧ j.castAdd n ∈ C ∧ 2 ≤ B.card
  · exact Or.inl hsep
  right
  let S := fieldSpectatorData (m := 2+a) (n := n) p
  by_cases hbig : ∃ X ∈ p, 2 ≤ X.1.card ∧ ∃ i : Fin (2+a), i.castAdd n ∈ X.1
  · obtain ⟨X, hX, hXlarge, i, hi⟩ := hbig
    have hXall (j : Fin (2+a)) : j.castAdd n ∈ X.1 := by
      obtain ⟨Y, ⟨hY, hj⟩, _⟩ := hp.1.2.1 (j.castAdd n)
      by_contra hj'
      have hXY : X.1 ≠ Y.1 := fun h => hj' (h.symm ▸ hj)
      exact hsep ⟨X.1,Y.1,i,j,fieldMember_positive hp X hX,fieldMember_positive hp Y hY,hXY,hi,hj,hXlarge⟩
    obtain ⟨p',hp',hs,he⟩ := fieldOneTransport c (b := b) hp X hX hXall
    exact ⟨g,p',hp',hg,hs,fun u v w h => he u v w (congrArg Prod.snd h)⟩
  · have hAtom (X : Finset (Fin (2+a+n)) × Bool) (hX : X ∈ p) (i : Fin (2+a))
        (hi : i.castAdd n ∈ X.1) : X = fieldSingletonEmbedding (2+a) n i := by
      have hsmall : X.1.card ≤ 1 := by
        by_contra! hc
        exact hbig ⟨X, hX, by omega, i, hi⟩
      have hs : ({i.castAdd n} : Finset (Fin (2+a+n))) = X.1 :=
        Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi)
          (by simpa only [Finset.card_singleton] using hsmall)
      exact Prod.ext hs.symm (hp.2.1 X hX)
    have hMember (i : Fin (2+a)) : fieldSingletonEmbedding (2+a) n i ∈ p := by
      obtain ⟨X, ⟨hX, hi⟩, _⟩ := hp.1.2.1 (i.castAdd n)
      exact hAtom X hX i hi ▸ hX
    have hEq : fieldGlueBlocks (fieldActiveSingletons (2+a) n) S = p := by
      refine fieldGlue_decompose hp fun X => ?_
      constructor
      · intro hX
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hX
        exact ⟨hMember i, i, (fieldSingleton_left i i).mpr rfl⟩
      · rintro ⟨hX,i,hi⟩
        rw [hAtom X hX i hi]
        exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
    have hOldAct := fieldActiveSingletons_blocks (2+a) n
    have hNewAct := fieldActiveSingletons_blocks (2+b) n
    have hOld : FieldBlocks g (fieldGlueBlocks (fieldActiveSingletons (2+a) n) S) := hEq.symm ▸ hp
    have hS := fieldGlue_spectators hOldAct hOld
    have hgEq : g = 2+a + S.card := by
      rw [← hOld.2.2, fieldGlue_card hOldAct, fieldActiveSingletons_card]
    refine ⟨2+b + S.card, fieldGlueBlocks (fieldActiveSingletons (2+b) n) S, ?_, by omega, by omega, ?_⟩
    · simpa only [fieldActiveSingletons_card] using fieldGlue_blocks hNewAct hS
    · intro u v w h
      rw [← hEq, fieldGlue_energy c hOldAct, fieldGlue_energy c hNewAct,
        fieldActiveSingletons_energy, fieldActiveSingletons_energy, congrArg Prod.fst h]

end QG.Scalar.Scattering
