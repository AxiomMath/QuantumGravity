import QG.Scalar.Dynamics.Einstein.Opening.OpeningMovingGuard

/-! Visible energy and the full frequency square imply the outer subtraction guard. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open private outerDyadic outerVisibleCut outerVisible_le_total
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The visible energy supplies a comparable candidate dyad and, together
with the soft frequency cap, forces at least five legs. -/
theorem broad_visible_guard (c : Constants) (first : ℕ) {B price : ℝ}
    (hFirst : r first * 128 ≤ B) {n : ℕ} (u : Shell n)
    (hTotal : Body.energy c u ≤ 16*B)
    (hVisible : B/32 ≤ rareReturn_outerVisibleEnergy c (((B/128)^4)⁻¹) u)
    (hSoft : ∀ i, frequency c (u i) ≤ (Real.sqrt B)⁻¹)
    (hSq : price < ∑ i, frequency c (u i)^2) :
    outerSubtractionEligible c first B price u := by
  change outerDyadic first * 128 ≤ B at hFirst
  have hFirstOne : 1 ≤ outerDyadic first := one_le_pow₀ (by norm_num)
  have hB128 : 128 ≤ B := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hFirstOne (by norm_num : 0 ≤ (128 : ℝ))).trans hFirst
  obtain ⟨j, hUpper, hNext⟩ := exists_nat_pow_near
    (show 1 ≤ B/64 by linarith only [hB128]) (by norm_num : (1 : ℝ) < 2)
  change outerDyadic j ≤ B/64 at hUpper
  have hLower : B/128 ≤ outerDyadic j := by
    change B/128 ≤ (2 : ℝ)^j
    rw [pow_succ] at hNext
    linarith only [hNext]
  have hMono : StrictMono outerDyadic := fun _ _ h =>
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h
  have hj : first ≤ j := hMono.le_iff_le.mp
    (((le_div_iff₀ (by norm_num : (0 : ℝ) < 128)).mpr hFirst).trans hLower)
  have hCut : outerVisibleCut j ≤ ((B/128)^4)⁻¹ := by
    unfold outerVisibleCut
    have hBase : 0 < B/128 := by linarith only [hB128]
    exact inv_anti₀ (pow_pos hBase 4) (pow_le_pow_left₀ hBase.le hLower 4)
  have hRead : rareReturn_outerVisibleEnergy c (((B/128)^4)⁻¹) u ≤
      rareReturn_outerVisibleEnergy c (outerVisibleCut j) u := by
    unfold rareReturn_outerVisibleEnergy
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : ((B/128)^4)⁻¹ ≤ frequency c (u i)
    · rw [ite_eq_left hi, ite_eq_left (hCut.trans hi)]
    · rw [ite_eq_right hi]
      split_ifs
      · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      · exact le_rfl
  have hVisibleAt : B/32 ≤ rareReturn_outerVisibleEnergy c (outerVisibleCut j) u :=
    hVisible.trans hRead
  have hSoftHalf : (Real.sqrt B)⁻¹ ≤ (1 : ℝ)/2 := calc
    _ ≤ (Real.sqrt 4)⁻¹ := inv_anti₀ (by norm_num)
      (Real.sqrt_le_sqrt (show (4 : ℝ) ≤ B by linarith only [hB128]))
    _ = _ := by norm_num
  have hCount : Body.energy c u ≤ (n : ℝ)/2 := by
    unfold Body.energy
    calc
      _ ≤ ∑ _ : Fin n, (1/2 : ℝ) := Finset.sum_le_sum fun i _ => (hSoft i).trans hSoftHalf
      _ = _ := by simp [div_eq_mul_inv]
  have hBodyLower := hVisibleAt.trans (outerVisible_le_total c j u)
  have hFive : 5 ≤ n := by
    exact_mod_cast (show (5 : ℝ) ≤ (n : ℝ) by linarith only [hB128, hBodyLower, hCount])
  have hSmall : price < outerSmallSquare c B u := by
    simpa only [outerSmallSquare, hSoft, ite_true] using hSq
  have hCandidate : outerVisibleEligible c first j u :=
    ⟨hj, (show outerDyadic j ≤ B/32 by linarith only [hB128, hUpper]).trans hVisibleAt⟩
  obtain ⟨l, hSelected, -⟩ := outerVisibleSelected_exists c first u ⟨j, hCandidate⟩
  have hjl : j ≤ l := le_of_not_gt fun h => hSelected.2 j h hCandidate
  exact ⟨hFive, hSmall, l, hSelected, hLower.trans (hMono.monotone hjl),
    (hSelected.1.2.trans (outerVisible_le_total c l u)).trans hTotal⟩

/-- Sectorwise visible-shell hypotheses fix the physical outer subtraction
projection on the completed carrier. -/
theorem broad_visible_projection (c : Constants) (first : ℕ) {B price : ℝ}
    (hFirst : r first * 128 ≤ B) {v : completedHilbert.E}
    (hSupport : ∀ n, ∀ᵐ u ∂volume, completedSectors.wave n v u ≠ 0 →
      Body.energy c u ≤ 16*B ∧
        B/32 ≤ rareReturn_outerVisibleEnergy c (((B/128)^4)⁻¹) u ∧
        (∀ i, frequency c (u i) ≤ (Real.sqrt B)⁻¹) ∧
        price < ∑ i, frequency c (u i)^2) :
    outerSubtractionProjection completedSectors c first B price v = v := by
  apply completedSectors.ext
  intro n
  filter_upwards [(outerSubtractionObservable c first B price).spectral_event
    completedSectors {1} (measurableSet_singleton 1) n v, hSupport n] with u hGuard hu
  refine hGuard.trans ?_
  rw [outerSubtraction_mem]
  by_cases h : completedSectors.wave n v u = 0
  · rw [h, ite_self]
  · obtain ⟨hTotal, hVisible, hSoft, hSq⟩ := hu h
    exact ite_eq_left (broad_visible_guard c first hFirst u hTotal hVisible hSoft hSq)

end QG.Scalar.Dynamics.Radiation
