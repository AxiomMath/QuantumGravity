import QG.Scalar.Scattering.DatedPackets.DatedGapFirst

/-! Index an ordered choice of the active slots and its complementary
spectator by one Cartesian permutation. -/

noncomputable section

open Finset

namespace QG.Scalar.Scattering

theorem datedOrders_two {E : Type} [AddCommMonoid E] (F : Fin 2 → Fin 2 → E) :
    ∑ i, ∑ l ∈ univ.erase i, F i l =
      ∑ σ : Equiv.Perm (Fin 2), F (σ 0) (σ 1) := by
  let I := (univ : Finset (Fin 2)).sigma fun i => univ.erase i
  suffices he : ∑ σ : Equiv.Perm (Fin 2), F (σ 0) (σ 1) = ∑ x ∈ I, F x.1 x.2 by
    simpa only [I, sum_sigma] using he.symm
  refine sum_bij (fun σ _ => ⟨σ 0, σ 1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    simp only [I, mem_sigma, mem_erase, mem_univ, ne_eq, σ.injective.eq_iff]
    decide
  · intro σ _ τ _ he
    have h0 : σ 0 = τ 0 := congrArg (fun x => x.1) he
    have h1 : σ 1 = τ 1 := congrArg (fun x => x.2) he
    ext1 i
    fin_cases i
    · exact h0
    · exact h1
  · rintro ⟨i, l⟩ h
    simp only [I, mem_sigma, mem_erase, mem_univ, true_and, and_true] at h
    have hinj : Function.Injective (![i,l] : Fin 2 → Fin 2) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj),mem_univ _,rfl⟩

theorem datedOrders_three {E : Type} [AddCommMonoid E] (F : Fin 3 → Fin 3 → Fin 3 → E) :
    ∑ i, ∑ l ∈ univ.erase i, ∑ m ∈ (univ.erase i).erase l, F i l m =
      ∑ σ : Equiv.Perm (Fin 3), F (σ 0) (σ 1) (σ 2) := by
  let I := (univ : Finset (Fin 3)).sigma fun i => (univ.erase i).sigma fun l => (univ.erase i).erase l
  suffices he : ∑ σ : Equiv.Perm (Fin 3), F (σ 0) (σ 1) (σ 2) = ∑ x ∈ I, F x.1 x.2.1 x.2.2 by
    simpa only [I, sum_sigma] using he.symm
  refine sum_bij (fun σ _ => ⟨σ 0, σ 1, σ 2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    simp only [I, mem_sigma, mem_erase, mem_univ, ne_eq, σ.injective.eq_iff]
    decide
  · intro σ _ τ _ he
    have h0 : σ 0 = τ 0 := congrArg (fun x => x.1) he
    have h1 : σ 1 = τ 1 := congrArg (fun x => x.2.1) he
    have h2 : σ 2 = τ 2 := congrArg (fun x => x.2.2) he
    ext1 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro ⟨i, l, m⟩ h
    simp only [I, mem_sigma, mem_erase, mem_univ, true_and, and_true] at h
    have hinj : Function.Injective (![i,l,m] : Fin 3 → Fin 3) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj),mem_univ _,rfl⟩

end QG.Scalar.Scattering
