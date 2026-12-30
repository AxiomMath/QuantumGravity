import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxWeights

/-! Uniform Newton estimates summed in the canonical weighted price. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private theorem weighted_inverse_bound {s j : ℕ} {Q C : ℝ} {b g : ℤ → Space3 → ℂ}
    {l : ℤ} (h : ∀ᵐ k ∂volume, ‖b l k‖ ≤
      C * ((‖shiftedFrequency Q l k‖ ^ j)⁻¹ * ‖g l k‖)) :
    ∀ᵐ k ∂volume, ‖weightedMode s b l k‖ ≤
      C * ((‖shiftedFrequency Q l k‖ ^ j)⁻¹ * ‖weightedMode s g l k‖) := by
  filter_upwards [h] with k hk
  simp only [norm_weightedMode]
  calc
    _ ≤ auxModeWeight s l k * (C * ((‖shiftedFrequency Q l k‖ ^ j)⁻¹ * ‖g l k‖)) :=
      mul_le_mul_of_nonneg_left hk (auxModeWeight_nonneg s l k)
    _ = _ := by ring

private theorem assemble_mode_inverse {s : ℕ} {Q : ℝ} {C : ℝ≥0∞} {b : ℤ → Space3 → ℂ}
    {A D₁ D₂ : ℤ → ℝ≥0∞}
    (hv : ∀ l, eLpNorm (weightedMode s b l) 1 volume ≤ C * A l)
    (hd : ∀ l i, eLpNorm (fun k => auxModeMultiplier Q i l k * weightedMode s b l k) 1 volume
        ≤ C * D₁ l ∧ eLpNorm (fun k => auxModeMultiplier Q i l k * weightedMode s b l k) 2 volume
        ≤ C * D₂ l) :
    auxModeCost s Q b ≤ C * ((∑' l, A l) + 3 * ((∑' l, D₁ l) + ∑' l, D₂ l)) := by
  calc
    auxModeCost s Q b ≤ ∑' l, (C * A l + ∑ _ : Axis, (C * D₁ l + C * D₂ l)) := by
      apply ENNReal.tsum_le_tsum
      intro l
      exact add_le_add (hv l) (Finset.sum_le_sum fun i _ => add_le_add (hd l i).1 (hd l i).2)
    _ = ∑' l, C * (A l + 3 * (D₁ l + D₂ l)) := by
      congr 1
      funext l
      simp only [Axis, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_add]

/-- The value-source inverse estimate at every harmonic, summed using the
canonical envelope weights and the three physical derivative multipliers. -/
theorem mode_value_source_inverse {s : ℕ} {Q C : ℝ} {b g : ℤ → Space3 → ℂ}
    (hb : ∀ l, AEStronglyMeasurable (b l) volume)
    (hg : ∀ l, AEStronglyMeasurable (g l) volume)
    (hC : 0 ≤ C)
    (h : ∀ l, ∀ᵐ k ∂volume, ‖b l k‖ ≤ C * ((‖shiftedFrequency Q l k‖ ^ 2)⁻¹ * ‖g l k‖)) :
    let M₁ := eLpNorm (nearInverse 2) 1 volume
    let M₂ := eLpNorm (nearInverse 1) 2 volume
    let A₁ := modeSourceNorm s 1 g
    let A₂ := modeSourceNorm s 2 g
    let Ainf := modeSourceNorm s ∞ g
    auxModeCost s Q b ≤ ENNReal.ofReal C *
      ((A₁ + M₁ * Ainf) + 3 * ((A₁ + M₂ * A₂) + (A₂ + M₂ * Ainf))) := by
  have hm (l : ℤ) := value_source_inverse (a := (Q * (l : ℝ)) • axis 2)
    (weightedMode_measurable (s := s) (hb l))
    (weightedMode_measurable (s := s) (hg l)) hC
    (weighted_inverse_bound (s := s) (h l))
  have hsum := assemble_mode_inverse (s := s) (Q := Q) (fun l => (hm l).1)
    (fun l i => by simpa only [auxModeMultiplier_eq_shifted, shiftedFrequency] using (hm l).2 i)
  simpa only [modeSourceNorm, ENNReal.tsum_add, ENNReal.tsum_mul_left] using hsum

/-- The divergence-source inverse estimate in the canonical price.
The source requires the weighted L¹ and L² norms only. -/
theorem mode_divergence_source_inverse {s : ℕ} {Q C : ℝ} {b g : ℤ → Space3 → ℂ}
    (hb : ∀ l, AEStronglyMeasurable (b l) volume)
    (hg : ∀ l, AEStronglyMeasurable (g l) volume)
    (hC : 0 ≤ C)
    (h : ∀ l, ∀ᵐ k ∂volume, ‖b l k‖ ≤ C * (‖shiftedFrequency Q l k‖⁻¹ * ‖g l k‖)) :
    let M₂ := eLpNorm (nearInverse 1) 2 volume
    let A₁ := modeSourceNorm s 1 g
    let A₂ := modeSourceNorm s 2 g
    auxModeCost s Q b ≤ ENNReal.ofReal C * ((A₁ + M₂ * A₂) + 3 * (A₁ + A₂)) := by
  have hm (l : ℤ) := divergence_source_inverse (a := (Q * (l : ℝ)) • axis 2)
    (weightedMode_measurable (s := s) (hb l))
    (weightedMode_measurable (s := s) (hg l)) hC
    (by
      have hw := weighted_inverse_bound (s := s) (j := 1) (Q := Q) (C := C) (b := b) (g := g) (l := l)
        (by simpa only [pow_one] using h l)
      simpa only [pow_one, shiftedFrequency] using hw)
  have hsum := assemble_mode_inverse (s := s) (Q := Q) (fun l => (hm l).1)
    (fun l i => by simpa only [auxModeMultiplier_eq_shifted, shiftedFrequency] using (hm l).2 i)
  simpa only [modeSourceNorm, ENNReal.tsum_add, ENNReal.tsum_mul_left] using hsum

end QG.Scalar.Geometry.AuxiliaryPrice
