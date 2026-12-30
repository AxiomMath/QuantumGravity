import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardGeometry
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity

/-! The physical hard disintegration on the concrete eight- and nine-leg patches. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.ReserveFibre

namespace QG.Scalar.Binding.MovingHardGeometry

private theorem patch_act {n : ℕ} (g : Space3 ≃ₗᵢ[ℝ] Space3) (e : Equiv.Perm (Fin n))
    {y : Shell n} (hy : y ∈ patch n) : (fun i => g (y (e i))) ∈ patch n := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · change (∑ i, g (y (e i))) = 0
    rw [← map_sum g, Equiv.sum_comp e y, hy.1.1, map_zero]
  · change (∑ i, ‖g (y (e i))‖) = 1
    simp only [g.norm_map, Equiv.sum_comp e (fun i => ‖y i‖)]
    exact hy.1.2
  · intro i
    simpa only [g.norm_map] using hy.2.1 (e i)
  · intro i j hij
    simpa only [g.norm_map] using hy.2.2.1 (e.injective.ne hij)
  · intro a ha
    exact g.toLinearEquiv.toAffineEquiv.affineIndependent_iff.mpr
      (hy.2.2.2 (e ∘ a) (e.injective.comp ha))

/-- The exact hard patch is invariant under orthogonal actions and every
permutation of the labelled legs. -/
theorem patch_invariant {n : ℕ} (g : Space3 ≃ₗᵢ[ℝ] Space3) (e : Equiv.Perm (Fin n))
    (y : Shell n) : (fun i => g (y (e i))) ∈ patch n ↔ y ∈ patch n := by
  constructor
  · intro hy
    simpa only [Equiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply] using
      patch_act g.symm e.symm hy
  · exact patch_act g e

/-- The regular normalized shape patch for either hard count has positive
rest mass and satisfies the physical leg cuts throughout the recoil cone. -/
def densityPatch (c : Constants) {n : ℕ} (hn : n + 1 = 8 ∨ n + 1 = 9) :
    HardFibreDensity.Patch c n where
  shapes := patch (n + 1)
  measurable := patch_measurable _
  invariant := patch_invariant
  legs k hk hcone := hardLeg hn c k hk.2.1 hcone
  mass_pos := restFibre_shape_pos c one_pos (patch_relative_open _) (patch_nonempty hn)

/-- The actual hard measure on the particle sector used by the cell. -/
def hardMeasure (c : Constants) (a : QG.Canonical.MovingProduct.Cell) :
    HardMeasure c a.hardCount := by
  cases h : a.parity
  · have hc : a.hardCount = 9 := by simp [QG.Canonical.MovingProduct.Cell.hardCount, h]
    exact hc ▸ (densityPatch c (n := 8) (Or.inr rfl)).hardMeasure
  · have hc : a.hardCount = 8 := by simp [QG.Canonical.MovingProduct.Cell.hardCount, h]
    exact hc ▸ (densityPatch c (n := 7) (Or.inl rfl)).hardMeasure

end QG.Scalar.Binding.MovingHardGeometry
