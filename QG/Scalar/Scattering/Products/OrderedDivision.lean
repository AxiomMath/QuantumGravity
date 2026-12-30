import QG.ScalarModel.Particle

/-! Division of the subset-indexed coefficients of an ordered mark series. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

variable {ι : Type} [DecidableEq ι] {H : Hilbert}
variable {o : H.E} {a b : Finset ι → H.E}

private theorem division_sdiff_ssubset {A B : Finset ι} (hB : B ∈ A.powerset.erase ∅) :
    A \ B ⊂ A :=
  sdiff_ssubset (mem_powerset.mp (mem_erase.mp hB).2)
    (nonempty_iff_ne_empty.mpr (mem_erase.mp hB).1)

private theorem division_eq_iff (ho : ⟪o, o⟫_ℂ = 1) (ha : a ∅ = o) (A : Finset ι) :
    (∑ B ∈ A.powerset, ⟪o, a B⟫_ℂ • b (A \ B)) = a A ↔
      b A = a A - ∑ B ∈ A.powerset.erase ∅, ⟪o, a B⟫_ℂ • b (A \ B) := by
  have hEmpty : (∅ : Finset ι) ∈ A.powerset := mem_powerset.mpr (empty_subset A)
  rw [← sum_erase_add _ _ hEmpty, ha, ho, sdiff_empty, one_smul, add_comm, eq_sub_iff_add_eq]

/-- The ordered mark coefficients admit a unique division by their vacuum series. -/
theorem orderedDivision (o : H.E) (ho : ⟪o, o⟫_ℂ = 1) (a : Finset ι → H.E)
    (ha : a ∅ = o) :
    ∃! b : Finset ι → H.E, ∀ A, (∑ B ∈ A.powerset, ⟪o, a B⟫_ℂ • b (A \ B)) = a A := by
  let step (A : Finset ι) (prev : ∀ T ⊂ A, H.E) : H.E :=
    a A - ∑ B ∈ (A.powerset.erase ∅).attach,
      ⟪o, a B.val⟫_ℂ • prev (A \ B.val) (division_sdiff_ssubset B.property)
  let solution : Finset ι → H.E := Finset.strongInduction step
  have hRec (A : Finset ι) :
      solution A = a A - ∑ B ∈ A.powerset.erase ∅, ⟪o, a B⟫_ℂ • solution (A \ B) := by
    change Finset.strongInduction step A = _
    rw [Finset.strongInduction_eq step A]
    exact congrArg (fun z : H.E => a A - z)
      (Finset.sum_attach (A.powerset.erase ∅) fun B => ⟪o, a B⟫_ℂ • solution (A \ B))
  refine ⟨solution, fun A => (division_eq_iff ho ha A).mpr (hRec A), ?_⟩
  intro other hOther
  funext A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rw [(division_eq_iff ho ha A).mp (hOther A), hRec A]
    congr 1
    apply Finset.sum_congr rfl
    intro B hB
    rw [ih _ (division_sdiff_ssubset hB)]

/-- Division preserves the empty coefficient. -/
theorem orderedDivision_empty (ho : ⟪o, o⟫_ℂ = 1) (ha : a ∅ = o)
    (hb : ∀ A, (∑ B ∈ A.powerset, ⟪o, a B⟫_ℂ • b (A \ B)) = a A) :
    b ∅ = o := by
  simpa [ha] using (division_eq_iff ho ha (∅ : Finset ι)).mp (hb ∅)

/-- Every nonempty divided coefficient has zero vacuum component. -/
theorem orderedDivision_orthogonal (ho : ⟪o, o⟫_ℂ = 1) (ha : a ∅ = o)
    (hb : ∀ A, (∑ B ∈ A.powerset, ⟪o, a B⟫_ℂ • b (A \ B)) = a A) :
    ∀ A ≠ ∅, ⟪o, b A⟫_ℂ = 0 := by
  have hEmpty := orderedDivision_empty ho ha hb
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hA
    rw [(division_eq_iff ho ha A).mp (hb A), inner_sub_right, inner_sum]
    simp only [inner_smul_right, sub_eq_zero]
    symm
    rw [Finset.sum_eq_single A]
    · rw [Finset.sdiff_self, hEmpty, ho, mul_one]
    · intro B hB hBA
      have hNonempty : A \ B ≠ ∅ := fun h =>
        hBA (Subset.antisymm (mem_powerset.mp (mem_erase.mp hB).2)
          (sdiff_eq_empty_iff_subset.mp h))
      rw [ih _ (division_sdiff_ssubset hB) hNonempty, mul_zero]
    · exact fun h => (h (mem_erase.mpr ⟨hA, mem_powerset.mpr Subset.rfl⟩)).elim

/-- A divided coefficient belongs to every complex submodule containing its raw sublist coefficients. -/
theorem orderedDivision_mem_submodule (ho : ⟪o, o⟫_ℂ = 1) (ha : a ∅ = o)
    (hb : ∀ A, (∑ B ∈ A.powerset, ⟪o, a B⟫_ℂ • b (A \ B)) = a A)
    (L : Submodule ℂ H.E) :
    ∀ A, (∀ B ⊆ A, a B ∈ L) → b A ∈ L := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hMem
    rw [(division_eq_iff ho ha A).mp (hb A)]
    refine L.sub_mem (hMem A Subset.rfl) (L.sum_mem fun B hB => ?_)
    exact L.smul_mem _ (ih _ (division_sdiff_ssubset hB)
      (fun T hT => hMem T (hT.trans sdiff_subset)))

end QG.Scalar.Scattering
