import QG.Scalar.Scattering.Products.FieldPhaseSplit

/-! Replacing the active blocks while keeping the spectator blocks fixed. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

private def fieldAssembleBlock {m n : ℕ} (L : Finset (Fin m)) (D : Finset (Fin n)) :
    Finset (Fin (m+n)) :=
  L.map (Fin.castAddEmb n) ∪ D.map (Fin.natAddEmb m)

private theorem fieldLeft_ne_right {m n : ℕ} (i : Fin m) (j : Fin n) :
    i.castAdd n ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = m + j.val at hv
  omega

private theorem fieldAssemble_left {m n : ℕ} (L : Finset (Fin m)) (D : Finset (Fin n)) (i : Fin m) :
    i.castAdd n ∈ fieldAssembleBlock L D ↔ i ∈ L := by
  constructor
  · intro hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (Finset.mem_map' (Fin.castAddEmb n)).mp h
    · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
      exact (fieldLeft_ne_right i j hj.symm).elim
  · intro hi
    exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hi)

private theorem fieldAssemble_right {m n : ℕ} (L : Finset (Fin m)) (D : Finset (Fin n)) (j : Fin n) :
    Fin.natAdd m j ∈ fieldAssembleBlock L D ↔ j ∈ D := by
  constructor
  · intro hj
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact (fieldLeft_ne_right i j hi).elim
    · exact (Finset.mem_map' (Fin.natAddEmb m)).mp h
  · intro hj
    exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ hj)

private def fieldSpectatorEmbedding (m n : ℕ) :
    Finset (Fin n) ↪ (Finset (Fin (m+n)) × Bool) where
  toFun B := (fieldAssembleBlock ∅ B, false)
  inj' := by
    intro B C h
    have he := congrArg Prod.fst h
    change fieldAssembleBlock (∅ : Finset (Fin m)) B = fieldAssembleBlock ∅ C at he
    exact Finset.ext fun j => (fieldAssemble_right ∅ B j).symm.trans
      (he ▸ fieldAssemble_right ∅ C j)

private theorem fieldSpectator_left {m n : ℕ} (B : Finset (Fin n)) (i : Fin m) :
    i.castAdd n ∉ (fieldSpectatorEmbedding m n B).1 := by
  exact fun hi => Finset.notMem_empty i ((fieldAssemble_left ∅ B i).mp hi)

private theorem fieldSpectator_right {m n : ℕ} (B : Finset (Fin n)) (j : Fin n) :
    Fin.natAdd m j ∈ (fieldSpectatorEmbedding m n B).1 ↔ j ∈ B := fieldAssemble_right ∅ B j

private def fieldGlueBlocks {m n : ℕ} (A : SignedPhasePartition (m+n)) (S : Finset (Finset (Fin n))) :
    SignedPhasePartition (m+n) :=
  A ∪ S.map (fieldSpectatorEmbedding m n)

private def FieldActiveBlocks {m n : ℕ} (A : SignedPhasePartition (m+n)) (D : Finset (Fin n)) : Prop :=
  (∀ X ∈ A, X.2 = false ∧ ∃ i : Fin m, i.castAdd n ∈ X.1) ∧
    (∀ i : Fin m, ∃! X, X ∈ A ∧ i.castAdd n ∈ X.1) ∧
    (∀ j ∈ D, ∃! X, X ∈ A ∧ Fin.natAdd m j ∈ X.1) ∧
    (∀ j ∉ D, ∀ X ∈ A, Fin.natAdd m j ∉ X.1)

private def FieldSpectatorBlocks {n : ℕ} (S : Finset (Finset (Fin n))) (D : Finset (Fin n)) : Prop :=
  (∀ B ∈ S, B.Nonempty) ∧
    (∀ j ∉ D, ∃! B, B ∈ S ∧ j ∈ B) ∧
    (∀ j ∈ D, ∀ B ∈ S, j ∉ B)

private theorem fieldGlue_disjoint {m n : ℕ} {A : SignedPhasePartition (m+n)} {D : Finset (Fin n)}
    (ha : FieldActiveBlocks A D) (S : Finset (Finset (Fin n))) :
    Disjoint A (S.map (fieldSpectatorEmbedding m n)) := by
  refine Finset.disjoint_left.mpr fun X hX hXS => ?_
  obtain ⟨i, hi⟩ := (ha.1 X hX).2
  obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp hXS
  exact fieldSpectator_left B i hi

private theorem fieldGlue_card {m n : ℕ} {A : SignedPhasePartition (m+n)} {D : Finset (Fin n)}
    (ha : FieldActiveBlocks A D) (S : Finset (Finset (Fin n))) :
    (fieldGlueBlocks A S).card = A.card + S.card := by
  rw [fieldGlueBlocks, Finset.card_union_of_disjoint (fieldGlue_disjoint ha S), Finset.card_map]

private theorem fieldOverlap_eq {k g : ℕ} {p : SignedPhasePartition k} (hp : FieldBlocks g p)
    {X Y : Finset (Fin k) × Bool} (hx : X ∈ p) (hy : Y ∈ p)
    {i : Fin k} (hiX : i ∈ X.1) (hiY : i ∈ Y.1) : X = Y := by
  obtain ⟨Z, _, hz⟩ := hp.1.2.1 i
  exact (hz X ⟨hx, hiX⟩).trans (hz Y ⟨hy, hiY⟩).symm

private theorem fieldGlue_spectators {m n g : ℕ} {A : SignedPhasePartition (m+n)}
    {S : Finset (Finset (Fin n))} {D : Finset (Fin n)} (ha : FieldActiveBlocks A D)
    (hp : FieldBlocks g (fieldGlueBlocks A S)) : FieldSpectatorBlocks S D := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    have hb : fieldSpectatorEmbedding m n B ∈ fieldGlueBlocks A S :=
      Finset.mem_union_right _ (Finset.mem_map_of_mem _ hB)
    obtain ⟨k, hk⟩ := hp.1.1 _ hb
    cases k using Fin.addCases with
    | left i => exact (fieldSpectator_left B i hk).elim
    | right j => exact ⟨j, (fieldSpectator_right B j).mp hk⟩
  · intro j hj
    obtain ⟨X, ⟨hX, hjX⟩, hu⟩ := hp.1.2.1 (Fin.natAdd m j)
    rcases Finset.mem_union.mp hX with hXA | hXS
    · exact (ha.2.2.2 j hj X hXA hjX).elim
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hXS
      refine ⟨B, ⟨hB, (fieldSpectator_right B j).mp hjX⟩, ?_⟩
      rintro C ⟨hC, hjC⟩
      exact (fieldSpectatorEmbedding m n).injective (hu _ ⟨
        Finset.mem_union_right _ (Finset.mem_map_of_mem _ hC), (fieldSpectator_right C j).mpr hjC⟩)
  · intro j hj B hB hjB
    obtain ⟨X, ⟨hX, hjX⟩, _⟩ := ha.2.2.1 j hj
    have he := fieldOverlap_eq hp (Finset.mem_union_left _ hX)
      (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hB)) hjX ((fieldSpectator_right B j).mpr hjB)
    exact Finset.disjoint_left.mp (fieldGlue_disjoint ha S) hX (he ▸ Finset.mem_map_of_mem _ hB)

private theorem fieldGlue_blocks {m n : ℕ} {A : SignedPhasePartition (m+n)}
    {S : Finset (Finset (Fin n))} {D : Finset (Fin n)} (ha : FieldActiveBlocks A D)
    (hs : FieldSpectatorBlocks S D) :
    FieldBlocks (A.card + S.card) (fieldGlueBlocks A S) := by
  have hPos (X : Finset (Fin (m+n)) × Bool) (hx : X ∈ fieldGlueBlocks A S) : X.2 = false := by
    rcases Finset.mem_union.mp hx with h | h
    · exact (ha.1 X h).1
    · obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp h
      rfl
  refine ⟨⟨?_, ?_, ?_⟩, hPos, fieldGlue_card ha S⟩
  · intro X hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, hi⟩ := (ha.1 X h).2
      exact ⟨_, hi⟩
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨j, hj⟩ := hs.1 B hB
      exact ⟨_, (fieldSpectator_right B j).mpr hj⟩
  · intro k
    cases k using Fin.addCases with
    | left i =>
      refine (existsUnique_congr fun X => ?_).mpr (ha.2.1 i)
      constructor
      · rintro ⟨hX, hi⟩
        rcases Finset.mem_union.mp hX with h | h
        · exact ⟨h, hi⟩
        · obtain ⟨B, _, rfl⟩ := Finset.mem_map.mp h
          exact (fieldSpectator_left B i hi).elim
      · exact fun ⟨h, hi⟩ => ⟨Finset.mem_union_left _ h, hi⟩
    | right j =>
      by_cases hj : j ∈ D
      · refine (existsUnique_congr fun X => ?_).mpr (ha.2.2.1 j hj)
        constructor
        · rintro ⟨hX, hjX⟩
          rcases Finset.mem_union.mp hX with h | h
          · exact ⟨h, hjX⟩
          · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp h
            exact (hs.2.2 j hj B hB ((fieldSpectator_right B j).mp hjX)).elim
        · exact fun ⟨h, hjX⟩ => ⟨Finset.mem_union_left _ h, hjX⟩
      · obtain ⟨B, ⟨hB, hjB⟩, huniq⟩ := hs.2.1 j hj
        refine ⟨fieldSpectatorEmbedding m n B,
          ⟨Finset.mem_union_right _ (Finset.mem_map_of_mem _ hB), (fieldSpectator_right B j).mpr hjB⟩, ?_⟩
        rintro X ⟨hX, hjX⟩
        rcases Finset.mem_union.mp hX with h | h
        · exact (ha.2.2.2 j hj X h hjX).elim
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp h
          exact congrArg (fieldSpectatorEmbedding m n) (huniq C ⟨hC, (fieldSpectator_right C j).mp hjX⟩)
  · have hfilter : (fieldGlueBlocks A S).filter (fun X => X.2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨hx, hsign⟩ := Finset.mem_filter.mp hx
      rw [hPos X hx] at hsign
      exact Bool.noConfusion hsign
    rw [hfilter, Finset.card_empty]
    exact Nat.zero_le _

private theorem fieldAssemble_sum (c : Constants) {m n : ℕ} (L : Finset (Fin m)) (D : Finset (Fin n))
    (u : Shell m) (w : Shell n) :
    (∑ i ∈ fieldAssembleBlock L D, c.hbar • Fin.append (c.hbar⁻¹ • u) w i) =
      (∑ i ∈ L, u i) + ∑ j ∈ D, c.hbar • w j := by
  have hd : Disjoint (L.map (Fin.castAddEmb n)) (D.map (Fin.natAddEmb m)) := by
    refine Finset.disjoint_left.mpr fun k hkL hkD => ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hkL
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hkD
    exact fieldLeft_ne_right i j (hi.trans hj.symm)
  rw [fieldAssembleBlock, Finset.sum_union hd, Finset.sum_map, Finset.sum_map]
  simp only [Fin.natAddEmb_apply, Fin.castAddEmb_apply, Fin.append_left, Fin.append_right, Pi.smul_apply,
    smul_inv_smul₀ c.quantum.ne']

private theorem fieldGlue_energy (c : Constants) {m n : ℕ} {A : SignedPhasePartition (m+n)}
    {D : Finset (Fin n)} (ha : FieldActiveBlocks A D) (S : Finset (Finset (Fin n))) (u : Shell m) (w : Shell n) :
    signedPhaseEnergy c (fieldGlueBlocks A S) (Fin.append (c.hbar⁻¹ • u) w) =
      signedPhaseEnergy c A (Fin.append (c.hbar⁻¹ • u) w) +
        ∑ B ∈ S, ‖∑ j ∈ B, c.hbar • w j‖ := by
  unfold fieldGlueBlocks signedPhaseEnergy
  rw [Finset.sum_union (fieldGlue_disjoint ha S), Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun B _ => ?_
  change (if false then (-1 : ℝ) else 1) *
    ‖∑ i ∈ fieldAssembleBlock (∅ : Finset (Fin m)) B, c.hbar • Fin.append (c.hbar⁻¹ • u) w i‖ = _
  rw [fieldAssemble_sum, Finset.sum_empty, zero_add]
  simp

end QG.Scalar.Scattering
