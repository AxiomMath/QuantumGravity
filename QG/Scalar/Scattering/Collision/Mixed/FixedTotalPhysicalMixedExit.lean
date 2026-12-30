import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedWickChart
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkWick

/-! The ordinary and added marked Wick crossings in scalar-first coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private measurable_higherOrdinaryBlock_entry from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick
open private addedMarkBlock_eq_slots from QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkWick

private theorem higherOrdinaryBlock_mixed_input_perm (A : CollisionData) (c : Constants)
    (n : ℕ) (σ : Equiv.Perm (Fin 2)) (p : Shell 2) (q : Shell (2+n))
    (i : Spins 2) (j : Spins (2+n)) :
    higherOrdinaryBlock A c univ 2 (2+n) (p ∘ σ) q (i ∘ σ) j =
      higherOrdinaryBlock A c univ 2 (2+n) p q i j := by
  by_cases h : 5 ≤ 2+(2+n)
  · simpa only [higherOrdinaryBlock, h, mem_univ, and_self, ite_true, Equiv.coe_refl, Function.comp_id] using
      ordinaryBlock_perm A c 2 (2+n) σ (Equiv.refl _) p q i j
  · simp only [higherOrdinaryBlock, h, false_and, ite_false, Pi.zero_apply]

private theorem markedWindow_input_perm (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (σ : Equiv.Perm (Fin 2)) :
    markedWindow A c (p ∘ σ) q a = markedWindow A c p q a := by
  let P := total p
  let m := invariantMass P
  let z := c.vertex*m
  let ρ := -minkowski P (nullVec (q a)) / m^2
  let N (k : Space3) := rest P (nullVec k)
  let ang (v u : Space3) := A.χ ((1+Real.log (1/z)) *
    (1 - inner ℝ (unitDirection (N v).2) (unitDirection (N u).2)))
  let hard (v : Space3) := A.χ (12 * (N v).1/m - 2)
  let B := A.zeta (z/A.Rs) * A.χ (ρ/z^6) * A.χ (z^4/ρ)
  unfold markedWindow
  rw [total_perm]
  change B * (∏ i, hard (p (σ i)) * ang (q a) (p (σ i))) *
      (∏ j ∈ Finset.univ.erase a, hard (q j) * ang (q a) (q j) * ∏ i, ang (p (σ i)) (q j)) =
    B * (∏ i, hard (p i) * ang (q a) (p i)) *
      (∏ j ∈ Finset.univ.erase a, hard (q j) * ang (q a) (q j) * ∏ i, ang (p i) (q j))
  rw [Equiv.prod_comp σ (fun i => hard (p i) * ang (q a) (p i))]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [Equiv.prod_comp σ (fun i => ang (p i) (q j))]

private theorem addedMarkSlot_input_perm (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    (σ : Equiv.Perm (Fin 2)) :
    addedMarkSlot A c (p ∘ σ) q a (i ∘ σ) j = addedMarkSlot A c p q a i j := by
  have hi : allScalar (i ∘ σ) ↔ allScalar i := by
    change (∀ l, i (σ l) = sc) ↔ (∀ l, i l = sc)
    exact (σ.surjective.forall (p := fun l => i l = sc)).symm
  have ht := treeEntry_permutation c 2 3 σ (Equiv.refl _) p q i j
  simp only [Function.comp_id, Equiv.coe_refl] at ht
  cases hja : j a with
  | inr _ => simp only [addedMarkSlot, hja]
  | inl _ =>
    simp only [addedMarkSlot, hja, markedWindow_input_perm, ht]
    split_ifs with h₁ h₂ h₃
    · rfl
    · exact (h₂ ⟨hi.mp h₁.1, h₁.2⟩).elim
    · exact (h₁ ⟨hi.mpr h₃.1, h₃.2⟩).elim
    · rfl

private theorem addedMarkBlock_mixed_input_perm (A : CollisionData) (c : Constants)
    (σ : Equiv.Perm (Fin 2)) (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    addedMarkBlock A c 2 3 (p ∘ σ) q (i ∘ σ) j = addedMarkBlock A c 2 3 p q i j := by
  simp only [addedMarkBlock_eq_slots, addedMarkSlot_input_perm]

/-- The ordinary exit is the spin-transformed laboratory column pulled to
the rest shape, with the scalar-first Bose normalization. -/
def fixedTotalPhysicalMixedOrdinaryEntry (A : CollisionData) (c : Constants) (n : ℕ)
    (P : Four) (u : AngularIndex) (v : OrdinaryRestIndex n) : ℂ :=
  ∑ j, fixedTotalMixedExitCoeff (higherOrdinaryBlock A c univ) n P u v j

/-- The added-mark exit has the same normalization and spin transport. -/
def fixedTotalPhysicalMixedAddedEntry (A : CollisionData) (c : Constants)
    (P : Four) (u : AngularIndex) (v : OrdinaryRestIndex 1) : ℂ :=
  ∑ j, fixedTotalMixedExitCoeff (addedMarkBlock A c) 1 P u v j

theorem fixedTotalPhysicalMixedOrdinaryEntry_eq (A : CollisionData) (c : Constants)
    (n : ℕ) (P : Four) (u : AngularIndex) (v : OrdinaryRestIndex n) :
    fixedTotalPhysicalMixedOrdinaryEntry A c n P u v = (Real.sqrt 2 : ℂ) *
      ∑ j, conj (fixedTotalSpinCoeff P v.1.val v.2 j) *
        ordinaryMixedRestEntry A c n P u (v.1,j) := by
  unfold fixedTotalPhysicalMixedOrdinaryEntry
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [fixedTotalMixedExitCoeff, ordinaryMixedRestEntry, Complex.real_smul]
  ring

theorem fixedTotalPhysicalMixedAddedEntry_eq (A : CollisionData) (c : Constants)
    (P : Four) (u : AngularIndex) (v : OrdinaryRestIndex 1) :
    fixedTotalPhysicalMixedAddedEntry A c P u v = (Real.sqrt 2 : ℂ) *
      ∑ j, conj (fixedTotalSpinCoeff P v.1.val v.2 j) *
        ((invariantMass P : ℂ) * markedRestKernel A c P u (v.1,j)) := by
  unfold fixedTotalPhysicalMixedAddedEntry
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hb : addedMarkBlock A c 2 (2+1) = addedMarkKernel A c :=
    addedMarkBlock_two_three A c
  simp only [fixedTotalMixedExitCoeff, pow_one, hb, addedMarkKernel, markedRestKernel]
  ring

/-- Exact outgoing ordinary Wick form on the physical angular wave and
the normalized rest output. The two spin matrices are represented by
physical incoming wave transport and the outgoing coefficient. -/
theorem fixedTotalLifted_physicalMixedOrdinary (A : CollisionData) (c : Constants)
    (n : ℕ) {P : Four} (hP : P ∈ futureCone) (u : FixedTotalOccupationSum P hP)
    (v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future)
    (hMixed : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      ∀ i : Spins 2, ¬ mixedPair i → fixedTotalOccupationWave (u 0) p i = 0) :
    fixedTotalLifted (higherOrdinaryBlock A c univ) P 0 n 0 (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) =
      ∑ a : Hel, ∑ j : Spins (2+n),
        ∫ z : Angle × RestShapes n,
          (∑ r, conj (fixedTotalOccupationWave (v n) z.2.val r) *
              fixedTotalMixedExitCoeff (higherOrdinaryBlock A c univ) n P (z.1,a) (z.2,r) j) *
            fixedTotalMixedAngularWave (u 0) (z.1,a) ∂(phaseTwo.prod (restShapeVolume n)) :=
  fixedTotalLifted_scalarFirst_restExit _ n hP u v hMixed
    (measurable_higherOrdinaryBlock_entry A c univ 0 n)
    (higherOrdinaryBlock_mixed_input_perm A c n)

/-- The added marked Wick form uses the very same output transport. -/
theorem fixedTotalLifted_physicalMixedAdded (A : CollisionData) (c : Constants)
    {P : Four} (hP : P ∈ futureCone) (u : FixedTotalOccupationSum P hP)
    (v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future)
    (hMixed : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      ∀ i : Spins 2, ¬ mixedPair i → fixedTotalOccupationWave (u 0) p i = 0) :
    fixedTotalLifted (addedMarkBlock A c) P 0 1 0 (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) =
      ∑ a : Hel, ∑ j : Spins 3,
        ∫ z : Angle × RestShapes 1,
          (∑ r, conj (fixedTotalOccupationWave (v 1) z.2.val r) *
              fixedTotalMixedExitCoeff (addedMarkBlock A c) 1 P (z.1,a) (z.2,r) j) *
            fixedTotalMixedAngularWave (u 0) (z.1,a) ∂(phaseTwo.prod (restShapeVolume 1)) := by
  apply fixedTotalLifted_scalarFirst_restExit _ 1 hP u v hMixed _ (addedMarkBlock_mixed_input_perm A c)
  intro i j
  change Measurable (fun z : Shell 2 × Shell 3 => addedMarkBlock A c 2 3 z.1 z.2 i j)
  simp only [addedMarkBlock_eq_slots]
  exact Finset.measurable_sum _ fun a _ => measurable_addedMarkSlot A c a i j

end QG.Scalar.Scattering
