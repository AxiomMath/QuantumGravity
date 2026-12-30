import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateSector
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOrderedPermutations

/-! An inner filling average can be absorbed into the full outer shell average. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel hiding assemble
open QG.ScalarModel.BH
open scoped BigOperators Classical

namespace QG.Scalar.Binding.PrivateSectorAverage

open PrivateSector (Weight weighted)
open MovingBlockSymmetrization (assemble blockPerm orderedCoefficient)
open QG.Canonical.ReserveFibre (symmetrization)
open private appendBlocks appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private appendBlocks_permute from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOrderedPermutations
open private symmetrize_chart_cover symmetrize_congr from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftedRow

variable {t h l : ℕ}

/-- The ordered read preserves almost-everywhere equality on the filling shell. -/
theorem weighted_congr (c : Constants) (A : Weight t h) {f u : Sector l}
    (hf : f =ᵐ[volume] u) : weighted c A f =ᵐ[volume] weighted c A u := by
  let e := appendMeasurableEquiv t h l
  have hs : MeasurePreserving e
      ((volume : Measure (Shell t)).prod ((volume : Measure (Shell h)).prod volume)) volume :=
    appendBlocks_preserving t h l
  have hp : ∀ᵐ p : Shell t × Shell h × Shell l
      ∂((volume : Measure (Shell t)).prod ((volume : Measure (Shell h)).prod volume)),
      f p.2.2 = u p.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hf)
  change ∀ᵐ k ∂volume, weighted c A f k = weighted c A u k
  rw [← hs.map_eq, e.measurableEmbedding.ae_map_iff]
  filter_upwards [hp] with p he
  funext σ
  change weighted c A f (appendBlocks t h l p) σ = weighted c A u (appendBlocks t h l p) σ
  simp only [weighted, orderedCoefficient, Equiv.symm_apply_apply, he]

private theorem momentum_perm (c : Constants) (k : Shell l) (π : Equiv.Perm (Fin l)) :
    Body.momentum c (k ∘ π) = Body.momentum c k :=
  congrArg (fun v : Space3 => c.length • v) (Equiv.sum_comp π k)

private theorem symmetrize_smul {m : ℕ} (a : ℂ) (v : Sector m) :
    symmetrize (a • v) = a • symmetrize v := by
  funext k σ
  simp only [symmetrize, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Any filling permutation extends by the identity on the travelling and
hard slots. Total filling momentum is invariant under that extension. -/
private theorem weighted_inner_sum (c : Constants) (A : Weight t h) (β : ℂ) (u : Sector l) :
    weighted c A (β • symmetrize u) =
      (β / (l.factorial : ℂ)) • (fun k σ => ∑ π : Equiv.Perm (Fin l),
        weighted c A u (k ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π)
          (σ ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π)) := by
  funext k η
  obtain ⟨p, rfl⟩ := (appendBlocks t h l).surjective k
  obtain ⟨s, rfl⟩ := (appendBlocks t h l).surjective η
  have hterm (π : Equiv.Perm (Fin l)) :
      weighted c A u
        (appendBlocks t h l p ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π)
        (appendBlocks t h l s ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π) =
      if s.2.1 = fun _ => sc then
        A p.1 s.1 p.2.1 (Body.momentum c p.2.2) * u (p.2.2 ∘ π) (s.2.2 ∘ π)
      else 0 := by
    rw [appendBlocks_permute, appendBlocks_permute]
    simp [weighted, orderedCoefficient, momentum_perm]
  simp only [Pi.smul_apply, smul_eq_mul, hterm]
  simp only [weighted, orderedCoefficient, Equiv.symm_apply_apply, symmetrize,
    Pi.smul_apply, smul_eq_mul]
  split_ifs with hs
  · rw [← Finset.mul_sum]
    ring
  · simp

/-- At arbitrary filling degree, the full outer symmetrization absorbs a
normalized inner filling average and retains its scalar prefactor. -/
theorem symmetrize_weighted_absorb (c : Constants) (A : Weight t h) (β : ℂ) (u : Sector l) :
    symmetrize (weighted c A (β • symmetrize u)) = β • symmetrize (weighted c A u) := by
  rw [weighted_inner_sum, symmetrize_smul, symmetrize_chart_cover]
  have hl : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_smul,
    div_mul_cancel₀ _ hl]

theorem symmetrize_weighted_assemble (c : Constants) (A : Weight t h) (u f : Sector (l + 3))
    (hf : f =ᵐ[volume] assemble (n := l) (h := 0) (l := 3) u) :
    symmetrize (weighted c A f) =ᵐ[volume]
      ((symmetrization l 0 3 : ℂ) • symmetrize (weighted c A u)) := by
  refine (symmetrize_congr (weighted_congr c A hf)).trans ?_
  exact Filter.EventuallyEq.of_eq (symmetrize_weighted_absorb c A _ u)

end QG.Scalar.Binding.PrivateSectorAverage
