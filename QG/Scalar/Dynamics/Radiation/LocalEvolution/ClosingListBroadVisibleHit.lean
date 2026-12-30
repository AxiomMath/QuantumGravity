import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadVisibleGuard

/-! The visible energy supplies the near-band hit and the two subtraction guards. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (nearBand)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_wave)
open QG.Scalar.Laboratory (NewtonHitSupport)
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem broad_visible_cut {B : ℝ} (hB : (128:ℝ)^4 ≤ B) :
    ((B/128)^4)⁻¹ ≤ (B^3)⁻¹ := by
  have hPos : 0 < B := (by norm_num : (0:ℝ) < 128^4).trans_le hB
  apply inv_anti₀ (pow_pos hPos 3)
  have hScale : 1 ≤ B / (128:ℝ)^4 := (le_div_iff₀ (by norm_num)).2
    (by simpa only [one_mul] using hB)
  calc
    B^3 ≤ B^3 * (B / (128:ℝ)^4) := le_mul_of_one_le_right (pow_nonneg hPos.le 3) hScale
    _ = (B/128)^4 := by rw [div_pow, ← mul_div_assoc]; ring

/-- A visible soft shell clears the outer guard and has the allowed number
of near-band legs. -/
theorem broad_visible_hit (c : Constants) (first : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {price : ℝ} {n : ℕ} (u : Shell n),
      Body.energy c u ∈ Icc (r j/16) (16*r j) →
      r j/32 ≤ rareReturn_outerVisibleEnergy c (((r j)^3)⁻¹) u →
      (∀ i, frequency c (u i) ≤ (Real.sqrt (r j))⁻¹) →
      price < ∑ i, frequency c (u i)^2 →
      outerSubtractionEligible c first (r j) price u ∧
        16 ≤ (trialActiveLegs (nearBand c j) u).card ∧
        (trialActiveLegs (nearBand c j) u).card ≤ ⌊(r j)^5⌋₊ := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop (r first * 128), hr.eventually_ge_atTop ((128:ℝ)^4)]
    with j hFirst hLarge
  intro price n u hEnergy hVisible hSoft hSq
  classical
  let B := r j
  let cut := (B^3)⁻¹
  let I := trialActiveLegs (nearBand c j) u
  have hB : 0 < B := (by norm_num : (0:ℝ) < 128^4).trans_le hLarge
  have hOne : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 128^4).trans hLarge
  have hCut : ((B/128)^4)⁻¹ ≤ cut := broad_visible_cut hLarge
  have hRead : rareReturn_outerVisibleEnergy c cut u ≤
      rareReturn_outerVisibleEnergy c (((B/128)^4)⁻¹) u := by
    unfold rareReturn_outerVisibleEnergy
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : cut ≤ frequency c (u i)
    · rw [ite_eq_left hi, ite_eq_left (hCut.trans hi)]
    · rw [ite_eq_right hi]
      split_ifs
      · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      · exact le_rfl
  have hMem (i : Fin n) : i ∈ I ↔ cut ≤ frequency c (u i) := by
    simp only [I, trialActiveLegs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => hi.1, fun hi => ⟨hi, hSoft i⟩⟩
  have hVisibleSum : rareReturn_outerVisibleEnergy c cut u = ∑ i ∈ I, frequency c (u i) := by
    rw [show I = Finset.univ.filter (fun i => cut ≤ frequency c (u i)) from by
      ext i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hMem i]
    rw [Finset.sum_filter]
    rfl
  refine ⟨broad_visible_guard c first hFirst u hEnergy.2 (hVisible.trans hRead) hSoft hSq, ?_, ?_⟩
  · have hSoftOne : (Real.sqrt B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hOne)
    have hCount : rareReturn_outerVisibleEnergy c cut u ≤ (I.card : ℝ) := by
      rw [hVisibleSum]
      calc
        _ ≤ ∑ _ ∈ I, (1:ℝ) := Finset.sum_le_sum fun i _ => (hSoft i).trans hSoftOne
        _ = _ := by simp
    have hMin : (16:ℝ) ≤ B/32 := by
      have : (512:ℝ) ≤ B := (by norm_num : (512:ℝ) ≤ 128^4).trans hLarge
      linarith only [this]
    exact_mod_cast hMin.trans (hVisible.trans hCount)
  · have hCount : (I.card : ℝ) * cut ≤ Body.energy c u := calc
      _ = ∑ _ ∈ I, cut := by simp
      _ ≤ ∑ i ∈ I, frequency c (u i) := Finset.sum_le_sum fun i hi => (hMem i).1 hi
      _ ≤ Body.energy c u := by
        unfold Body.energy
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ =>
          mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hCard : (I.card : ℝ) ≤ 16 * B^4 := by
      have hDiv : (I.card : ℝ) / B^3 ≤ 16 * B := by
        rw [div_eq_mul_inv]
        exact hCount.trans hEnergy.2
      exact ((div_le_iff₀ (pow_pos hB 3)).1 hDiv).trans_eq (by ring)
    apply Nat.le_floor
    exact hCard.trans (by
      calc
        16 * B^4 ≤ B * B^4 :=
          mul_le_mul_of_nonneg_right ((by norm_num : (16:ℝ) ≤ 128^4).trans hLarge)
            (pow_nonneg hB.le 4)
        _ = B^5 := by ring)

/-- The same visible-shell read fixes the outer and middle projections
and supplies the completed-sector hit support. -/
theorem broad_visible_middle (c : Constants) (first : ℕ) (stage : ℕ → ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {v : completedHilbert.E},
      (∀ n, ∀ᵐ u ∂volume, completedSectors.wave n v u ≠ 0 →
        Body.energy c u ∈ Icc (r j/16) (16*r j) ∧
        r j/32 ≤ rareReturn_outerVisibleEnergy c (((r j)^3)⁻¹) u ∧
        (∀ i, frequency c (u i) ≤ (Real.sqrt (r j))⁻¹) ∧
        (stage j:ℝ)^(-3/4:ℝ) < ∑ i, frequency c (u i)^2) →
      outerSubtractionProjection completedSectors c first (r j) ((stage j:ℝ)^(-3/4:ℝ)) v = v ∧
      middle c first stage j v = v ∧ NewtonHitSupport c j v := by
  filter_upwards [broad_visible_hit c first] with j hHit
  intro v hSupport
  let price := (stage j:ℝ)^(-3/4:ℝ)
  have hOn (n : ℕ) : ∀ᵐ u ∂volume, completedSectors.wave n v u ≠ 0 →
      (outerSubtractionEligible c first (r j) price u ∧ Body.energy c u ∈ Icc (r j/16) (16*r j)) ∧
      16 ≤ (trialActiveLegs (nearBand c j) u).card ∧
      (trialActiveLegs (nearBand c j) u).card ≤ ⌊(r j)^5⌋₊ := by
    filter_upwards [hSupport n] with u hu hn
    obtain ⟨hEnergy, hVisible, hSoft, hSq⟩ := hu hn
    obtain ⟨hEligible, hCount⟩ := hHit u hEnergy hVisible hSoft hSq
    exact ⟨⟨hEligible, hEnergy⟩, hCount⟩
  refine ⟨?_, ?_, fun n => (hOn n).mono fun _ h hn => (h hn).2⟩
  · apply completedSectors.ext
    intro n
    filter_upwards [(outerSubtractionObservable c first (r j) price).spectral_event
      completedSectors {1} (measurableSet_singleton 1) n v, hOn n] with u hGuard hu
    refine hGuard.trans ?_
    rw [outerSubtraction_mem]
    by_cases h : completedSectors.wave n v u = 0
    · rw [h, ite_self]
    · exact ite_eq_left (hu h).1.1
  · apply completedSectors.ext
    intro n
    filter_upwards [middle_wave c first stage j n v, hOn n] with u hMiddle hu
    refine hMiddle.trans ?_
    by_cases h : completedSectors.wave n v u = 0
    · rw [h, ite_self]
    · exact ite_eq_left (hu h).1

end QG.Scalar.Dynamics.Radiation
