import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadExterior
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadSoftBand

/-! A band-two column with exterior support satisfies the soft band and
the carrier grid once the omitted legs are restored to the grid sum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields
open Canonical.RadialDelay (Windows legEnergy)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand newton_colour_mono)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- The band-two energy bound controls the energy omitted by the
exterior cut. Restoring those legs still leaves the carrier grid margin. -/
theorem broad_exterior_band (c : Constants) (W : Windows) (Ec : ℝ) {l d e : ℝ}
    (hl : 0 < l) (hd : 0 < d) (he : |e-d| ≤ d/4000) (I : Finset (Set ℝ))
    (hI : ∀ V ∈ I, MeasurableSet V) :
    let t := l*(e/c.mass)/8
    let q := (W.stage (l^5):ℝ)^(-(23/32) : ℝ)
    ∀ {v : completedHilbert.E}, (base c).F.energy.P (newtonColourBand d 2) v = v →
      (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
        BroadExterior c l d q (21*t/20) I m k) →
      BroadSoftBand c W l d v ∧
        (t + 2*(6*c.hbar*l/c.mass) ≤ 3*t/2 →
          (∀ m (k : Shell m), (freeTotal c.hbar k).1 ∈ newtonColourBand d 4 →
            (∀ V ∈ I, (∑ i, V.indicator id (legEnergy c (l • k i))) ≤ 7*t/4) →
            ¬ Canonical.CellRegion.carrier c W Ec k) →
          BroadGrid c W Ec l d v) := by
  intro t q v hv hExterior
  let leg (p : Space3) := c.hbar*‖p‖
  have hBand := broad_wave_band_fixed c (I := newtonColourBand d 2) measurableSet_Icc hv
  have hSplit {m : ℕ} (k : Shell m) (f : Space3 → ℝ) :
      (∑ i, if leg (k i) < (l^2)⁻¹ then f (k i) else 0) +
        (∑ i, if (l^2)⁻¹ ≤ leg (k i) then f (k i) else 0) = ∑ i, f (k i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : leg (k i) < (l^2)⁻¹
    · rw [ite_eq_left h, ite_eq_right (not_le_of_gt h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (le_of_not_gt h), zero_add]
  have hHidden {m : ℕ} (k : Shell m) (h₂ : (freeTotal c.hbar k).1 ∈ newtonColourBand d 2)
      (hExt : BroadExterior c l d q (21*t/20) I m k) :
      (∑ i, if leg (k i) < (l^2)⁻¹ then leg (k i) else 0) ≤ 7*d/1000 := by
    have hTotal : (∑ i, if leg (k i) < (l^2)⁻¹ then leg (k i) else 0) +
        (∑ i, if (l^2)⁻¹ ≤ leg (k i) then leg (k i) else 0) = (freeTotal c.hbar k).1 :=
      (hSplit k leg).trans (freeTotal_time k).symm
    have hUpper : (freeTotal c.hbar k).1 ≤ d + 2*(d/1000) := h₂.2
    have hLower : 199*d/200 ≤ ∑ i, if (l^2)⁻¹ ≤ leg (k i) then leg (k i) else 0 := hExt.2.1
    linarith only [hTotal, hUpper, hLower]
  have hSq {m : ℕ} (k : Shell m) :
      (∑ i, if (l^2)⁻¹ ≤ leg (k i) then frequency c (k i)^2 else 0) ≤
        ∑ i, frequency c (k i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    split
    · exact le_rfl
    · exact sq_nonneg _
  have hq : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  constructor
  · intro m
    filter_upwards [hBand m, hExterior m] with k h₂ hExt hn
    refine ⟨newton_colour_mono hd (by norm_num : (2 : ℝ) ≤ 3) (h₂ hn), (hExt hn).1,
      (hHidden k (h₂ hn) (hExt hn)).trans (by linarith only [hd]), ?_⟩
    exact lt_of_le_of_lt (show 8*q ≤ 10*q by linarith only [hq])
      (lt_of_lt_of_le (hExt hn).2.2.1 (hSq k))
  intro hSlack hExclude
  have hm := mass_pos c
  have heLower := (abs_le.mp he).1
  have hePos : 0 < e := by linarith only [heLower, hd]
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hScale : 0 ≤ l/c.mass := (div_pos hl hm).le
  have hScaled : (l/c.mass)*(7*d/1000) ≤ 57*t/1000 := by
    have hBase : 7*d/1000 ≤ 57*(e/8)/1000 := by linarith only [heLower, hd]
    have hMul := mul_le_mul_of_nonneg_left hBase hScale
    convert hMul using 1
    dsimp only [t]
    ring
  have hLeg (p : Space3) : legEnergy c (l • p) = (l/c.mass)*leg p := by
    rw [legEnergy, norm_smul, Real.norm_of_nonneg hl.le]
    dsimp only [leg]
    ring
  have hGridHidden {m : ℕ} (k : Shell m) (V : Set ℝ) :
      (∑ i, if leg (k i) < (l^2)⁻¹ then V.indicator id (legEnergy c (l • k i)) else 0) ≤
      (l/c.mass)*(∑ i, if leg (k i) < (l^2)⁻¹ then leg (k i) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hp : leg (k i) < (l^2)⁻¹
    · rw [ite_eq_left hp, ite_eq_left hp, ← hLeg]
      by_cases hi : legEnergy c (l • k i) ∈ V
      · rw [indicator_of_mem hi, id_eq]
      · rw [indicator_of_notMem hi]
        exact Canonical.CellRegion.legEnergy_nonneg c _
    · rw [ite_eq_right hp, ite_eq_right hp, mul_zero]
  refine ⟨hl, 23*t/20, I, by linarith only [hSlack, ht], hI, ?_, ?_⟩
  · intro m k hk hGrid
    exact hExclude m k hk (fun V hV => (hGrid V hV).trans (by linarith only [ht]))
  · intro m
    filter_upwards [hBand m, hExterior m] with k h₂ hExt hn V hV
    have hLow := ((hGridHidden k V).trans
      (mul_le_mul_of_nonneg_left (hHidden k (h₂ hn) (hExt hn)) hScale)).trans hScaled
    have hHigh := (hExt hn).2.2.2 V hV
    rw [← hSplit k (fun p => V.indicator id (legEnergy c (l • p)))]
    linarith only [hLow, hHigh, ht]

end QG.Scalar.Dynamics.Radiation
