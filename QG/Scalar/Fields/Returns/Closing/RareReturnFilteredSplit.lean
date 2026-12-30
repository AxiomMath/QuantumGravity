import QG.Scalar.Fields.Returns.Closing.RareReturnQuadraticColumn

/-! Separate shear and gap cut contributions in the maximal pair energy graph. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private angularRarePair rarePairPrefactor pairWeight_measurable from QG.Scalar.Fields.Returns.Laws.RareFilters
open private tensorScalarSector tensorScalarValue tensorScalarSector_sub weightedPairSlot
  tensorScalar_weighted_integral single_pair_energy_graph filtered_pair_slot_integrable wave_sub_ae
  from QG.Scalar.Fields.Returns.Laws.RareFilterGraph

theorem filteredRarePair_split (c : Constants) (d : History) (A G : Space3 × Space3 → ℝ)
    (z : Space3 × Space3) (i j : Axis) :
    filteredRarePair c d A G z i j =
      (A z : ℂ) * angularRarePair c d z i j +
        (G z : ℂ) * (rarePair c d z i j - angularRarePair c d z i j) := by
  simp only [filteredRarePair, angularRarePair, rarePair, rarePairPrefactor, div_eq_mul_inv, one_mul]
  ring

/-- Both cutoff changes act on their own summands, with the tensor and
scalar momenta in their prescribed order. -/
theorem filteredRarePair_cut_difference (c : Constants) (d : History)
    (A G A' G' : Space3 × Space3 → ℝ) (z : Space3 × Space3) (i j : Axis) :
    filteredRarePair c d A G z i j - filteredRarePair c d A' G' z i j =
      ((A z - A' z : ℝ) : ℂ) * angularRarePair c d z i j +
        ((G z - G' z : ℝ) : ℂ) * (rarePair c d z i j - angularRarePair c d z i j) := by
  rw [filteredRarePair_split, filteredRarePair_split]
  push_cast
  ring

theorem filteredRarePairSector_split (c : Constants) (d : History) (A G : Space3 × Space3 → ℝ) :
    filteredRarePairSector c d A G = filteredRarePairSector c d A 0 + filteredRarePairSector c d 0 G := by
  funext k s
  simp only [filteredRarePairSector, tensorScalarSector, Pi.add_apply]
  rcases h₀ : s 0 with ⟨i, j⟩ | u <;> rcases h₁ : s 1 with ⟨m, n⟩ | v <;>
    simp_all [tensorScalarValue, filteredRarePair_split, add_div]

/-- The squared maximal graph output of a difference of cutoff pairs is
exactly the weighted Lebesgue error of the two ordered momentum kernels. -/
theorem filteredRarePair_cut_graph_error {H : Hilbert} (S : Sectors H) (c : Constants)
    (d : History) (hd : closing c d) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    {A G A' G' : Space3 × Space3 → ℝ}
    (hA : Measurable A) (hG : Measurable G) (hA' : Measurable A') (hG' : Measurable G')
    (hAb : ∀ᵐ z ∂volume, ‖A z‖ ≤ 1) (hGb : ∀ᵐ z ∂volume, ‖G z‖ ≤ 1)
    (hAb' : ∀ᵐ z ∂volume, ‖A' z‖ ≤ 1) (hGb' : ∀ᵐ z ∂volume, ‖G' z‖ ≤ 1)
    {v v' : H.E} (hv : S.wave 2 v =ᵐ[volume] filteredRarePairSector c d A G)
    (hv' : S.wave 2 v' =ᵐ[volume] filteredRarePairSector c d A' G')
    (h0 : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0)
    (h0' : ∀ n, n ≠ 2 → S.wave n v' =ᵐ[volume] 0) :
    ∃ y, Graph ((S.fock c.hbar).energy.power (a / 2)) (v - v') y ∧
      ‖y‖ ^ 2 = ∑ i : Axis, ∑ j : Axis, ∫ z : Space3 × Space3,
        (1 + (quantum c z.1 + quantum c z.2).1) ^ a *
          ‖((A z - A' z : ℝ) : ℂ) * angularRarePair c d z i j +
            ((G z - G' z : ℝ) : ℂ) * (rarePair c d z i j - angularRarePair c d z i j)‖ ^ 2 := by
  let u (z : Space3 × Space3) (i j : Axis) : ℂ :=
    filteredRarePair c d A G z i j - filteredRarePair c d A' G' z i j
  have hu (i j : Axis) : Integrable (weightedPairSlot c a u i j) := by
    have h := (filtered_pair_slot_integrable c d hd ha hA hG hAb hGb i j).add
      (filtered_pair_slot_integrable c d hd ha hA' hG' hAb' hGb' i j)
    let w (z : Space3 × Space3) : ℝ := (1 + (quantum c z.1 + quantum c z.2).1) ^ a
    have hw (z : Space3 × Space3) : 0 ≤ w z := by
      dsimp [w, quantum, nullVec]
      have := c.quantum
      positivity
    refine (h.const_mul 2).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((pairWeight_measurable c ha.1).mul
        (((filteredRarePair_measurable c d hA hG i j).sub
          (filteredRarePair_measurable c d hA' hG' i j)).norm.pow_const 2)).aestronglyMeasurable
    · change ‖w z * ‖u z i j‖ ^ 2‖ ≤ 2 * (w z * ‖filteredRarePair c d A G z i j‖ ^ 2 +
      w z * ‖filteredRarePair c d A' G' z i j‖ ^ 2)
      rw [Real.norm_of_nonneg (mul_nonneg (hw z) (sq_nonneg _))]
      have hle := norm_sub_le (filteredRarePair c d A G z i j) (filteredRarePair c d A' G' z i j)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hprod := mul_le_mul_of_nonneg_left hsq (hw z)
      have hdiff : (‖filteredRarePair c d A G z i j‖ + ‖filteredRarePair c d A' G' z i j‖)^2 ≤
          2 * (‖filteredRarePair c d A G z i j‖^2 + ‖filteredRarePair c d A' G' z i j‖^2) := by
        nlinarith only [sq_nonneg (‖filteredRarePair c d A G z i j‖ - ‖filteredRarePair c d A' G' z i j‖)]
      exact hprod.trans ((mul_le_mul_of_nonneg_left hdiff (hw z)).trans_eq (by ring))
  have he : S.wave 2 (v - v') =ᵐ[volume] tensorScalarSector u := by
    have h := (wave_sub_ae S 2 v v').trans (hv.sub hv')
    change S.wave 2 (v - v') =ᵐ[volume]
      tensorScalarSector (filteredRarePair c d A G) - tensorScalarSector (filteredRarePair c d A' G') at h
    rw [tensorScalarSector_sub] at h
    exact h
  have hz (n : ℕ) (hn : n ≠ 2) : S.wave n (v - v') =ᵐ[volume] 0 := by
    simpa only [sub_zero] using (wave_sub_ae S n v v').trans ((h0 n hn).sub (h0' n hn))
  obtain ⟨hi, hint⟩ := tensorScalar_weighted_integral c a u hu
  obtain ⟨y, hy, hnorm⟩ := single_pair_energy_graph S c a he hz hi
  refine ⟨y, hy, hnorm.trans (hint.trans ?_)⟩
  simp only [weightedPairSlot, u, filteredRarePair_cut_difference]

end QG.Scalar.Fields
