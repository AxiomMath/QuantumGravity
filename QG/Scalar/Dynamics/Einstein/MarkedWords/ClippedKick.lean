import QG.Scalar.Dynamics.Einstein.MarkedWords.CapRemoval
import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameWait
import QG.Scalar.Dynamics.Einstein.MarkedWords.SharpKick

/-! The signed Stone generator on a fixed column with ordinary and clipped-square caps. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Witness QG.Approximation
open QG.Scalar.Fields QG.Scalar.Integration

namespace QG.Scalar.Dynamics.Radiation

open private reached_wait_capped_power from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private clipSpectrum clipSpectrum_nonnegative clipMomentGraph_iff from
  QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The two caps give a uniform bound on the signed kick in the price frame. -/
theorem clipped_kick_price {c : Constants}
    (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (w : Field (finalCut F p o)) (z : Label) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L →
      ∀ {A : ℝ}, 1 ≤ A → ∀ {v : completedHilbert.E},
        ClippedCaps c K A v → F.placement.map v = v →
        ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator
            (priceFrame (registeredFactors F p o) v) d ∧
          ‖d‖ ≤ C * L^(23/15 : ℝ) * A^(23/15 : ℝ) * ‖v‖ := by
  obtain ⟨D, hD, hRemoval⟩ := ClippedCaps.removal (c := c) hK
  obtain ⟨M, hM, hKick⟩ := response_sharp_kick w (lateShear c) completedSectors whiteBasis rfl z
  have hD₀ : 0 ≤ 1 + D := add_nonneg zero_le_one hD
  have hConstant : 1 ≤ (1 + D)^(1/2 : ℝ) + (1 + D) :=
    (le_add_of_nonneg_right hD).trans (le_add_of_nonneg_left (Real.rpow_nonneg hD₀ _))
  refine ⟨M * ((1 + D)^(1/2 : ℝ) + (1 + D)), one_le_mul_of_one_le_of_one_le hM hConstant, ?_⟩
  intro L hL t ht A hA v hCaps hFix
  obtain ⟨hEnergy, hClip⟩ := hRemoval hA v hCaps
  have hA₀ := zero_le_one.trans hA
  have hCapScale {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) :
      (1 + D * A^s)^q ≤ (1 + D)^q * A^(s*q) := by
    have hPower := Real.one_le_rpow hA hs
    rw [Real.rpow_mul hA₀, ← Real.mul_rpow hD₀ (zero_le_one.trans hPower)]
    apply Real.rpow_le_rpow (by positivity) _ hq
    rw [add_mul, one_mul]
    exact add_le_add_left hPower _
  obtain ⟨a, ha, haN⟩ := reached_wait_capped_power (completedSectors.fock c.hbar).energy
    (completedSectors.energyScale c.quantum).nonnegative
    (mul_nonneg hD (Real.rpow_nonneg hA₀ (46/15)))
    (by norm_num : (0 : ℝ) ≤ 1/2) hEnergy
  obtain ⟨b, hb, hbN⟩ := reached_wait_capped_power (clipSpectrum completedSectors)
    (clipSpectrum_nonnegative completedSectors)
    (mul_nonneg hD (Real.rpow_nonneg hA₀ (23/15))) zero_le_one hClip
  have hFrame : (finalCut F p o).J.symm (priceFrame (registeredFactors F p o) v) = v := by
    change (finalCut F p o).J.symm ((finalCut F p o).J (F.placement.map.symm v)) = v
    exact ((finalCut F p o).J.symm_apply_apply _).trans
      (F.placement.map.symm_apply_eq.mpr hFix.symm)
  obtain ⟨d, hd, hdN⟩ := hKick hL t ht (by rwa [hFrame])
    (by rw [hFrame]; exact (clipMomentGraph_iff completedSectors v b).mpr hb)
  have haPrice : ‖a‖ ≤ (1 + D)^(1/2 : ℝ) * A^(23/15 : ℝ) * ‖v‖ := by
    have h := hCapScale (by norm_num : (0 : ℝ) ≤ 46/15) (by norm_num : (0 : ℝ) ≤ 1/2)
    rw [show (46/15 : ℝ) * (1/2) = 23/15 by norm_num] at h
    exact haN.trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  have hbPrice : ‖b‖ ≤ (1 + D) * A^(23/15 : ℝ) * ‖v‖ := by
    have h := hCapScale (by norm_num : (0 : ℝ) ≤ 23/15) (zero_le_one : (0 : ℝ) ≤ 1)
    simp only [Real.rpow_one, mul_one] at h hbN
    exact hbN.trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  have hLPower : L^(3/2 : ℝ) ≤ L^(23/15 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  refine ⟨d, hd, hdN.trans ?_⟩
  calc
    _ ≤ M * (L^(23/15 : ℝ) * ((1 + D)^(1/2 : ℝ) * A^(23/15 : ℝ) * ‖v‖) +
             L^(23/15 : ℝ) * ((1 + D) * A^(23/15 : ℝ) * ‖v‖)) := by
      have hL₀ := Real.rpow_nonneg (zero_le_one.trans hL) (23/15 : ℝ)
      exact mul_le_mul_of_nonneg_left
        (add_le_add
          ((mul_le_mul_of_nonneg_right hLPower (norm_nonneg a)).trans
            (mul_le_mul_of_nonneg_left haPrice hL₀))
          (mul_le_mul_of_nonneg_left hbPrice hL₀))
        (zero_le_one.trans hM)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
