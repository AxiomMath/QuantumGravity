import QG.Scalar.Scattering.Collision.Angular.MixedChartSector

/-! The physical injection and normalization of mixed angular sections. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem mixedChartLabel_spin_zero (f : Four → Angular) :
    ∀ k i, ¬mixedPairOccupation i → mixedChartLabel f k i = 0 := by
  intro k i hi
  apply mixedChartLabel_zero_off_slot
  rintro a rfl
  apply hi
  rw [mixedPairOccupation_two]
  exact Or.inl ⟨rfl, by simp [sc]⟩

theorem mixedChartLabel_inject_projection (p : Packets x) {f : Four → Angular}
    (hf : Ordered (cartesian c (mixedChartLabel f))) :
    mixedPairProjection x (p.inject 2 (mixedChartLabel f)) = p.inject 2 (mixedChartLabel f) :=
  inject_mixed_spin_support p hf (mixedChartLabel_spin_zero f)

theorem mixedChartLabel_inject_support (p : Packets x) {D : ℝ} {f : Four → Angular}
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hD : ∀ P, D < P.1 → f P = 0) :
    mixedPairProjection x (p.inject 2 (mixedChartLabel f)) = p.inject 2 (mixedChartLabel f) ∧
      boundedEnergy x D (p.inject 2 (mixedChartLabel f)) := by
  apply inject_mixed_support p hf (mixedChartLabel_spin_zero f)
  intro k i hi
  have he := hD (total k) hi
  cases h₀ : i 0 <;> cases h₁ : i 1 <;> simp [mixedChartLabel, h₀, h₁, he]

private abbrev swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem univ_perm_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {Equiv.refl _, swapTwo} := by
  classical
  have hne : Equiv.refl (Fin 2) ≠ swapTwo := by
    intro h
    have he := Equiv.congr_fun h (0 : Fin 2)
    simp [swapTwo] at he
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

theorem symmetrize_two_slots (f : Sector 2) (k : Shell 2) (i : Spins 2) :
    symmetrize f k i = (f k i + f (k ∘ swapTwo) (i ∘ swapTwo)) / 2 := by
  classical
  have hne : Equiv.refl (Fin 2) ≠ swapTwo := by
    intro h
    have he := Equiv.congr_fun h (0 : Fin 2)
    simp [swapTwo] at he
  unfold symmetrize
  rw [univ_perm_two, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  rfl

private theorem cartesian_mixedChartLabel_disjoint (c : Constants) {f g : Four → Angular}
    (k : Shell 2) (i : Spins 2) :
    cartesian c (mixedChartLabel f) k i = 0 ∨
      cartesian c (mixedChartLabel g) (k ∘ swapTwo) (i ∘ swapTwo) = 0 := by
  cases h₀ : i 0 with
  | inl a => exact Or.inl (by simp [cartesian, mixedChartLabel, h₀])
  | inr a =>
    cases h₁ : i 1 <;> exact Or.inr (by simp [cartesian, mixedChartLabel, swapTwo, h₀, h₁])

/-- Symmetrization of the scalar-first label retains exactly half of the
unsymmetrized Cartesian pairing. The two permutations have disjoint
polarization support. -/
theorem sectorInner_mixedChartLabel (c : Constants) {f g : Four → Angular}
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hg : Ordered (cartesian c (mixedChartLabel g))) :
    sectorInner (symmetrize (cartesian c (mixedChartLabel f)))
      (symmetrize (cartesian c (mixedChartLabel g))) =
      (1 / 2 : ℂ) * sectorInner (cartesian c (mixedChartLabel f))
        (cartesian c (mixedChartLabel g)) := by
  let U := cartesian c (mixedChartLabel f)
  let V := cartesian c (mixedChartLabel g)
  let F (k : Shell 2) : ℂ := ∑ i, conj (U k i) * V k i
  have hF : Integrable F volume := integrable_finsetSum _ fun i _ =>
    ((hf.1 i).star).integrable_mul (hg.1 i)
  have hP := Boson.shell_perm_preserving swapTwo
  have hI : (∫ k, F (k ∘ swapTwo)) = ∫ k, F k := by
    calc
      _ = ∫ k, F k ∂Measure.map (fun k : Shell 2 => k ∘ swapTwo) volume :=
        (integral_map hP.measurable.aemeasurable (by rw [hP.map_eq]; exact hF.aestronglyMeasurable)).symm
      _ = _ := by rw [hP.map_eq]
  have hperm (k : Shell 2) :
      (∑ i : Spins 2, conj (U (k ∘ swapTwo) (i ∘ swapTwo)) * V (k ∘ swapTwo) (i ∘ swapTwo)) =
        F (k ∘ swapTwo) :=
    (Equiv.sum_comp (Equiv.arrowCongr swapTwo.symm (Equiv.refl Component))
      (fun i : Spins 2 => conj (U (k ∘ swapTwo) i) * V (k ∘ swapTwo) i))
  have hpoint (k : Shell 2) :
      (∑ i, conj (symmetrize U k i) * symmetrize V k i) =
        (1 / 4 : ℂ) * (F k + F (k ∘ swapTwo)) := by
    rw [← hperm k]
    simp only [F, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain h₁ | h₁ := cartesian_mixedChartLabel_disjoint c (f := f) (g := g) k i
    all_goals obtain h₂ | h₂ := cartesian_mixedChartLabel_disjoint c (f := g) (g := f) k i
    all_goals simp [symmetrize_two_slots, map_div₀, map_add, map_ofNat, U, V, h₁, h₂] <;> ring
  change (∫ k, ∑ i, conj (symmetrize U k i) * symmetrize V k i) = (1 / 2 : ℂ) * (∫ k, F k)
  simp_rw [hpoint]
  rw [integral_const_mul]
  change (1 / 4 : ℂ) * (∫ k, F k + (F ∘ fun k : Shell 2 => k ∘ swapTwo) k) = _
  rw [integral_add hF (hP.integrable_comp_of_integrable hF)]
  change (1 / 4 : ℂ) * ((∫ k, F k) + (∫ k, F (k ∘ swapTwo))) = _
  rw [hI]
  ring

end QG.Scalar.Scattering
