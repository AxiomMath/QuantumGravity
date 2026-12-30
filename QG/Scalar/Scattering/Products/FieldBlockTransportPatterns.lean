import QG.Scalar.Scattering.Products.FieldBlockTransportAssembly

/-! The active group containing the full pair, and the singleton active groups. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

open private fieldAssembleBlock fieldAssemble_left fieldAssemble_right fieldAssemble_sum
  fieldLeft_ne_right fieldSpectatorEmbedding fieldSpectator_left fieldSpectator_right
  FieldActiveBlocks fieldGlueBlocks from QG.Scalar.Scattering.Products.FieldBlockTransportAssembly

private def fieldRightPart {m n : ℕ} (X : Finset (Fin (m+n))) : Finset (Fin n) :=
  Finset.univ.filter fun j => Fin.natAdd m j ∈ X

private theorem fieldRightPart_mem {m n : ℕ} (X : Finset (Fin (m+n))) (j : Fin n) :
    j ∈ fieldRightPart X ↔ Fin.natAdd m j ∈ X := by
  simp [fieldRightPart]

private theorem fieldAllRecover {m n : ℕ} (X : Finset (Fin (m+n)))
    (h : ∀ i : Fin m, i.castAdd n ∈ X) :
    fieldAssembleBlock (Finset.univ : Finset (Fin m)) (fieldRightPart X) = X := by
  ext k
  cases k using Fin.addCases with
  | left i => exact (fieldAssemble_left _ _ i).trans (iff_of_true (Finset.mem_univ i) (h i))
  | right j => exact (fieldAssemble_right _ _ j).trans (fieldRightPart_mem X j)

private theorem fieldSpectatorRecover {m n g : ℕ} {p : SignedPhasePartition (m+n)}
    (hp : FieldBlocks g p) (X : Finset (Fin (m+n)) × Bool) (hX : X ∈ p)
    (h : ∀ i : Fin m, i.castAdd n ∉ X.1) :
    fieldSpectatorEmbedding m n (fieldRightPart X.1) = X := by
  apply Prod.ext
  · ext k
    cases k using Fin.addCases with
    | left i => exact iff_of_false (fieldSpectator_left _ i) (h i)
    | right j => exact (fieldSpectator_right _ j).trans (fieldRightPart_mem X.1 j)
  · exact (hp.2.1 X hX).symm

private def fieldSpectatorData {m n : ℕ} (p : SignedPhasePartition (m+n)) : Finset (Finset (Fin n)) :=
  (p.filter fun X => ∀ i : Fin m, i.castAdd n ∉ X.1).image fun X => fieldRightPart X.1

private theorem fieldGlue_decompose {m n g : ℕ} {p A : SignedPhasePartition (m+n)} (hp : FieldBlocks g p)
    (hA : ∀ X, X ∈ A ↔ X ∈ p ∧ ∃ i : Fin m, i.castAdd n ∈ X.1) :
    fieldGlueBlocks A (fieldSpectatorData p) = p := by
  have hs : (fieldSpectatorData p).map (fieldSpectatorEmbedding m n) =
      p.filter fun X => ∀ i : Fin m, i.castAdd n ∉ X.1 := by
    ext X
    constructor
    · intro h
      obtain ⟨B, hB, he⟩ := Finset.mem_map.mp h
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hYp, hYleft⟩ := Finset.mem_filter.mp hY
      have he' := (fieldSpectatorRecover hp Y hYp hYleft).symm.trans he
      exact he' ▸ hY
    · intro h
      obtain ⟨hXp, hXleft⟩ := Finset.mem_filter.mp h
      exact Finset.mem_map.mpr ⟨fieldRightPart X.1, Finset.mem_image.mpr ⟨X, h, rfl⟩,
        fieldSpectatorRecover hp X hXp hXleft⟩
  rw [fieldGlueBlocks, hs]
  ext X
  rw [Finset.mem_union, Finset.mem_filter, hA]
  constructor
  · exact fun h => h.elim And.left And.left
  · intro hX
    by_cases h : ∃ i : Fin m, i.castAdd n ∈ X.1
    · exact Or.inl ⟨hX, h⟩
    · exact Or.inr ⟨hX, fun i hi => h ⟨i, hi⟩⟩

private def fieldActiveOne (m : ℕ) {n : ℕ} (D : Finset (Fin n)) : SignedPhasePartition (m+n) :=
  {(fieldAssembleBlock Finset.univ D, false)}

private theorem fieldActiveOne_blocks (m : ℕ) (hm : 0 < m) {n : ℕ} (D : Finset (Fin n)) :
    FieldActiveBlocks (fieldActiveOne m D) D := by
  let X : Finset (Fin (m+n)) × Bool := (fieldAssembleBlock Finset.univ D, false)
  have hX : X ∈ fieldActiveOne m D := Finset.mem_singleton_self X
  have huniq (Y) (hY : Y ∈ fieldActiveOne m D) : Y = X := Finset.mem_singleton.mp hY
  have hleft (i : Fin m) : i.castAdd n ∈ X.1 := (fieldAssemble_left _ _ i).mpr (Finset.mem_univ i)
  have hright (j : Fin n) : Fin.natAdd m j ∈ X.1 ↔ j ∈ D := fieldAssemble_right _ _ j
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y hY
    rw [huniq Y hY]
    exact ⟨rfl, ⟨⟨0, hm⟩, hleft _⟩⟩
  · intro i
    exact ⟨X, ⟨hX, hleft i⟩, fun Y hY => huniq Y hY.1⟩
  · intro j hj
    exact ⟨X, ⟨hX, (hright j).mpr hj⟩, fun Y hY => huniq Y hY.1⟩
  · intro j hj Y hY
    rw [huniq Y hY, hright]
    exact hj

private theorem fieldActiveOne_card (m : ℕ) {n : ℕ} (D : Finset (Fin n)) :
    (fieldActiveOne m D).card = 1 := Finset.card_singleton _

private theorem fieldActiveOne_energy (c : Constants) {m n : ℕ} (D : Finset (Fin n))
    (u : Shell m) (w : Shell n) :
    signedPhaseEnergy c (fieldActiveOne m D) (Fin.append (c.hbar⁻¹ • u) w) =
      ‖(total u).2 + ∑ j ∈ D, c.hbar • w j‖ := by
  simp only [signedPhaseEnergy, fieldActiveOne, Finset.sum_singleton, Bool.false_eq_true,
    ite_false, one_mul, fieldAssemble_sum, total, Prod.snd_sum, nullVec]

private def fieldSingletonEmbedding (m n : ℕ) :
    Fin m ↪ (Finset (Fin (m+n)) × Bool) where
  toFun i := ({i.castAdd n}, false)
  inj' := by
    intro i j h
    exact Fin.castAdd_injective m n (Finset.singleton_inj.mp (congrArg Prod.fst h))

private def fieldActiveSingletons (m n : ℕ) : SignedPhasePartition (m+n) :=
  Finset.univ.map (fieldSingletonEmbedding m n)

private theorem fieldSingleton_left {m n : ℕ} (i j : Fin m) :
    i.castAdd n ∈ (fieldSingletonEmbedding m n j).1 ↔ i = j := by
  change i.castAdd n ∈ ({j.castAdd n} : Finset (Fin (m+n))) ↔ i = j
  rw [Finset.mem_singleton]
  exact (Fin.castAdd_injective m n).eq_iff

private theorem fieldActiveSingletons_blocks (m n : ℕ) :
    FieldActiveBlocks (fieldActiveSingletons m n) ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hX
    exact ⟨rfl, ⟨i, (fieldSingleton_left i i).mpr rfl⟩⟩
  · intro i
    refine ⟨fieldSingletonEmbedding m n i,
      ⟨Finset.mem_map_of_mem _ (Finset.mem_univ i), (fieldSingleton_left i i).mpr rfl⟩, ?_⟩
    rintro X ⟨hX, hiX⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hX
    exact congrArg (fieldSingletonEmbedding m n) ((fieldSingleton_left i j).mp hiX).symm
  · intro j hj
    exact (Finset.notMem_empty j hj).elim
  · intro j _ X hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hX
    change Fin.natAdd m j ∉ ({i.castAdd n} : Finset (Fin (m+n)))
    exact fun hj => fieldLeft_ne_right i j (Finset.mem_singleton.mp hj).symm

private theorem fieldActiveSingletons_card (m n : ℕ) :
    (fieldActiveSingletons m n).card = m := by
  simp [fieldActiveSingletons]

private theorem fieldActiveSingletons_energy (c : Constants) {m n : ℕ} (u : Shell m) (w : Shell n) :
    signedPhaseEnergy c (fieldActiveSingletons m n) (Fin.append (c.hbar⁻¹ • u) w) = (total u).1 := by
  rw [signedPhaseEnergy, fieldActiveSingletons, Finset.sum_map, total, Prod.fst_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (if false then (-1 : ℝ) else 1) *
    ‖∑ k ∈ ({i.castAdd n} : Finset (Fin (m+n))), c.hbar • Fin.append (c.hbar⁻¹ • u) w k‖ = ‖u i‖
  simp only [Bool.false_eq_true, ite_false, one_mul, Finset.sum_singleton, Fin.append_left,
    Pi.smul_apply, smul_inv_smul₀ c.quantum.ne']

end QG.Scalar.Scattering
