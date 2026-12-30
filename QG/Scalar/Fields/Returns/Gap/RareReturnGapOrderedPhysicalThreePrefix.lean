import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalReturn

/-! Pass from ordered shell outputs to the finite chronological prefix on
the original occupation projections. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns

/-- Exact summation of a three-particle descendant branch. The first
prefix acts in occupation one and the assembled second prefix acts in
occupation two, with output in occupation three. -/
theorem rareReturn_ordered_physicalThreePrefix_wave {H : Hilbert}
    (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (A B : Finset ℕ) (T : ℕ → Op H) (F : ℕ × ℕ → Sector 3) {u : H.E}
    (hu : rareReturn_orderedOccupation S 1 u = u)
    (hY : ∀ ab : ℕ × ℕ, ab ∈ A ×ˢ B →
      let y := T ab.2 (rareReturn_ordered_physicalOpeningShell S c cut D ab.1 u)
      (S.wave 3 y =ᵐ[volume] F ab) ∧ ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0) :
    let v := rareReturn_orderedRaise S 1 (rareReturn_ordered_physicalOpening S c cut D A) u
    let y := rareReturn_orderedRaise S 2 (∑ b ∈ B, T b) v
    (S.wave 3 y =ᵐ[volume] ∑ ab ∈ A ×ˢ B, F ab) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  intro v y
  have hp₂ : rareReturn_orderedOccupation S 2 (rareReturn_ordered_physicalOpening S c cut D A u) =
      rareReturn_ordered_physicalOpening S c cut D A u :=
    rareReturn_ordered_physical_pure S 2 (fun _ hm => rareReturn_ordered_physicalOpening_pure S c cut D A u hm)
  have hv : v = rareReturn_ordered_physicalOpening S c cut D A u := by
    dsimp only [v]
    rw [orderedRaise_apply, hu]
    exact hp₂
  let I := A ×ˢ B
  let Y (ab : ℕ × ℕ) := T ab.2 (rareReturn_ordered_physicalOpeningShell S c cut D ab.1 u)
  have hsum : (∑ b ∈ B, T b) v = ∑ ab ∈ I, Y ab := by
    dsimp only [I]
    rw [hv, rareReturn_ordered_physicalOpening, sum_apply, sum_apply, Finset.sum_product]
    simp only [map_sum, Y]
    exact Finset.sum_comm
  have hzero (m : ℕ) (hm : m ≠ 3) : S.wave m (∑ ab ∈ I, Y ab) =ᵐ[volume] 0 := by
    have hAll := ae_all_iff.mpr (fun ab : ℕ × ℕ => ae_all_iff.mpr fun hab : ab ∈ I =>
      (hY ab hab).2 m hm)
    filter_upwards [wave_sum S I Y m, hAll] with k hk h₀
    rw [hk, Finset.sum_apply]
    exact Finset.sum_eq_zero fun ab hab => h₀ ab hab
  have hy : y = ∑ ab ∈ I, Y ab := by
    have hv₂ : rareReturn_orderedOccupation S 2 v = v := by rw [hv, hp₂]
    dsimp only [y]
    rw [orderedRaise_apply, hv₂, hsum]
    exact rareReturn_ordered_physical_pure S 3 hzero
  rw [hy]
  refine ⟨?_, hzero⟩
  have hAll := ae_all_iff.mpr (fun ab : ℕ × ℕ => ae_all_iff.mpr fun hab : ab ∈ I =>
    (hY ab hab).1)
  filter_upwards [wave_sum S I Y 3, hAll] with k hk h₁
  rw [hk, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun ab hab => h₁ ab hab

end QG.Scalar.Fields
