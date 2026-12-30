import QG.Scalar.Fields.Probes.Moments.ResponseWeightedSuffix
import QG.Scalar.Fields.Probes.Moments.ResponsePlacementMoment
import QG.Boson.Diagonal

/-! Realization of the clipped response moment on the actual Fock wave
    support, with the original placement price on an increased column. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Recognition

/-- The additive removal moment as a shell observable on the actual sectors. -/
def responseMomentObservable : ShellObservable ℝ where
  value n k := ∑ i : Fin n, responseRemovalLeg (k i)
  measurable _ := Finset.measurable_sum _ fun i _ =>
    responseRemovalLeg_measurable.comp (measurable_pi_apply i)
  perm _ σ k := Equiv.sum_comp σ (fun j => responseRemovalLeg (k j))

/-- A wave enclosure with clipped additive moment at most `R` supplies the
    actual moment graph of the column, with the exact multiplier bound. -/
theorem response_momentGraph_of_support {H : Hilbert} (S : Sectors H) (d : ℕ)
    {R : ℝ} (v : H.E)
    (hSupport : ∀ n, ∀ᵐ k ∂volume, responseMomentObservable.value n k ≤ R ∨ S.wave n v k = 0) :
    ∃ z, ResponseMomentGraph S d v z ∧ ‖z‖ ≤ Real.sqrt ((1 + R) ^ d) * ‖v‖ := by
  let B := Real.sqrt ((1 + R) ^ d)
  let g (q : ℝ) : ℂ := (min B (Real.sqrt ((1 + q) ^ d)) : ℝ)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hnorm (q : ℝ) : ‖g q‖ ≤ B := by
    have hg : 0 ≤ min B (Real.sqrt ((1 + q) ^ d)) := le_min hB (Real.sqrt_nonneg _)
    change ‖((min B (Real.sqrt ((1 + q) ^ d)) : ℝ) : ℂ)‖ ≤ B
    rw [Complex.norm_real, Real.norm_of_nonneg hg]
    exact min_le_left _ _
  have hg : IsBoundedBorel g := ⟨by unfold g; fun_prop, B, hnorm⟩
  let A := responseMomentObservable.spectral S
  let z := A.bounded g v
  refine ⟨z, ?_, ((A.bounded g).le_opNorm v).trans ?_⟩
  · intro n
    filter_upwards [hSupport n, responseMomentObservable.spectral_bounded S hg n v] with k hk hz
    rw [show S.wave n z k = g (responseMomentObservable.value n k) • S.wave n v k from hz]
    rcases hk with hk | hk
    · have hn : 0 ≤ responseMomentObservable.value n k := by
        change 0 ≤ ∑ i : Fin n, responseRemovalLeg (k i)
        exact Finset.sum_nonneg fun _ _ => responseRemovalLeg_nonneg _
      have hp : 0 ≤ 1 + responseMomentObservable.value n k := by linarith only [hn]
      have hq : 1 + responseMomentObservable.value n k ≤ 1 + R := by linarith only [hk]
      have hle : responseMomentSector d k ≤ B := Real.sqrt_le_sqrt (pow_le_pow_left₀ hp hq d)
      change ((min B (responseMomentSector d k) : ℝ) : ℂ) • S.wave n v k = _
      rw [min_eq_right hle]
    · rw [hk, smul_zero, smul_zero]
  · exact mul_le_mul_of_nonneg_right (boundedNorm A hg hB hnorm) (norm_nonneg _)

private theorem response_moment_below_shear_edge {n : ℕ} (k : Shell n) (s t : Finset (Fin n))
    (hCover : ∀ i, ‖k i‖ ≤ 2 → i ∈ s ∨ i ∈ t) :
    responseMomentObservable.value n k ≤
      (∑ i ∈ s, ‖k i‖ ^ (23 / 15 : ℝ)) + ∑ i ∈ t, ‖k i‖ ^ (23 / 15 : ℝ) := by
  classical
  let u := Finset.univ.filter (fun i => ‖k i‖ ≤ 2)
  have hsub : u ⊆ s ∪ t := by
    intro i hi
    exact Finset.mem_union.mpr (hCover i (Finset.mem_filter.mp hi).2)
  have hu : responseMomentObservable.value n k = ∑ i ∈ u, ‖k i‖ ^ (23 / 15 : ℝ) := by
    unfold responseMomentObservable responseRemovalLeg
    simp only [u, Finset.sum_filter]
  rw [hu]
  calc
    _ ≤ ∑ i ∈ s ∪ t, ‖k i‖ ^ (23 / 15 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ _ := by
      have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun i => ‖k i‖ ^ (23 / 15 : ℝ))
      have hp : 0 ≤ ∑ i ∈ s ∩ t, ‖k i‖ ^ (23 / 15 : ℝ) :=
        Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
      linarith only [h, hp]

/-- The enlarged placement enclosure supplies the clipped moment graphs
    with the original price, for all active degrees. Legs strictly above
    the shear edge are absent from the removal moment. -/
theorem response_momentGraph_of_placement {H : Hilbert} (S : Sectors H) (d : ℕ)
    {scale A K B₁ B₂ B₃ : ℝ} (hs : 1 ≤ scale) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hPrice : scale ^ (3 / 5 : ℝ) ≤ K * A) (v : H.E)
    (hSupport : ∀ n, ∀ᵐ k ∂volume, (∃ s t : Finset (Fin n),
      (∀ i, ‖k i‖ ≤ 2 → i ∈ s ∨ i ∈ t) ∧ (∀ i ∈ t, ‖k i‖ ≤ 2) ∧
      (∑ i ∈ s, ‖k i‖) ≤ B₁ * scale ∧
      (∑ i ∈ s, ‖k i‖ ^ (2 : ℝ)) ≤ B₂ * scale ^ (17 / 20 : ℝ) ∧
      (∑ i ∈ t, ‖k i‖) ≤ B₃ * scale ^ (79 / 100 : ℝ)) ∨ S.wave n v k = 0) :
    let R := (B₁ ^ (7 / 15 : ℝ) * B₂ ^ (8 / 15 : ℝ) + (2 : ℝ) ^ (8 / 15 : ℝ) * B₃) *
      K ^ (23 / 15 : ℝ) * A ^ (23 / 15 : ℝ)
    ∃ z, ResponseMomentGraph S d v z ∧ ‖z‖ ≤ Real.sqrt ((1 + R) ^ d) * ‖v‖ := by
  dsimp only
  apply response_momentGraph_of_support S d v
  intro n
  filter_upwards [hSupport n] with k hk
  rcases hk with ⟨s,t,hcover,ht,h₁,h₂,h₃⟩ | hz
  · exact Or.inl ((response_moment_below_shear_edge k s t hcover).trans
      (response_placement_twoRemoval_moment s t (fun i => ‖k i‖) hs hA hK hB₁ hB₂ hB₃
        (by norm_num) hPrice (fun _ _ => norm_nonneg _) (fun i hi => ⟨norm_nonneg _, ht i hi⟩) h₁ h₂ h₃))
  · exact Or.inr hz

end QG.Scalar.Fields
