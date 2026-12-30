import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.Flow.AmplitudeCore

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false

open Set
open private weighted_amp_of_bound normAmp_weighted_le normAmp_add_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private norm_congr from QG.Scalar.Geometry.Flow.Composition

theorem flight_frame_middle (c : Constants) {M : ℝ} (hM : 1 ≤ M) :
    ∀ η > (0:ℝ), ∃ ε > (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {f : Amp},
      X 1 f → Amplitude (toAmp c f) → xNorm 1 f ≤ M*l^3 →
      normAmp (toAmp c f) ≤ ε → normAmp f ≤ η*l := by

  intro η hη
  let D := max 1 (2 * M / η)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hHighBudget : M / D ≤ η / 2 := by
    apply (div_le_iff₀ hD).mpr
    have h := (div_le_iff₀ hη).mp (le_max_right 1 (2 * M / η))
    linarith only [h]
  let A := Real.sqrt (c.hbar * D)
  have hA : 0 < A := Real.sqrt_pos.mpr (mul_pos c.quantum hD)
  let ε := η / (2 * A)
  have hε : 0 < ε := div_pos hη (mul_pos (by norm_num) hA)
  refine ⟨ε, hε, ?_⟩
  intro l hl f hf hAmp hNorm hSmall
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let ρ := D * l ^ 2
  have hρ : 0 < ρ := mul_pos hD (pow_pos hl₀ _)
  let U : Set Space3 := {k | ‖k‖ < ρ}
  let root (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  let low := U.indicator root
  let high := Uᶜ.indicator (fun k => (bracket k)⁻¹)
  have hU : MeasurableSet U := measurableSet_lt measurable_norm measurable_const
  have hLow : Measurable low := by
    apply Measurable.indicator _ hU
    exact Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_norm)
  have hHigh : Measurable high := by
    apply Measurable.indicator _ hU.compl
    exact (show Measurable bracket by unfold bracket; fun_prop).inv
  have hBracket (k : Space3) : 0 < bracket k := Real.sqrt_pos.mpr (by positivity)
  have hLowBound (k : Space3) : |low k| ≤ A * l := by
    by_cases hk : k ∈ U
    · change |U.indicator root k| ≤ A * l
      rw [indicator_of_mem hk, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        root k ≤ Real.sqrt (c.hbar * ρ) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_lt hk) c.quantum.le)
        _ = A * l := by
          rw [show c.hbar * ρ = (c.hbar * D) * l ^ 2 by dsimp [ρ]; ring,
            Real.sqrt_mul (mul_nonneg c.quantum.le hD.le), Real.sqrt_sq hl₀.le]
    · change |U.indicator root k| ≤ A * l
      rw [indicator_of_notMem hk, abs_zero]
      exact mul_nonneg hA.le hl₀.le
  have hHighBound (k : Space3) : |high k| ≤ ρ⁻¹ := by
    by_cases hk : k ∈ Uᶜ
    · change |Uᶜ.indicator (fun j => (bracket j)⁻¹) k| ≤ ρ⁻¹
      rw [indicator_of_mem hk, abs_of_nonneg (inv_nonneg.mpr (hBracket k).le)]
      have hkρ : ρ ≤ ‖k‖ := le_of_not_gt hk
      have hNormBracket : ‖k‖ ≤ bracket k :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
      exact inv_anti₀ hρ (hkρ.trans hNormBracket)
    · change |Uᶜ.indicator (fun j => (bracket j)⁻¹) k| ≤ ρ⁻¹
      rw [indicator_of_notMem hk, abs_zero]
      exact inv_nonneg.mpr hρ.le
  let g := weightedAmp (toAmp c f) low
  let q := weightedAmp (xWeight 1 f) high
  have hSplit : f =ᵐ[volume] g + q := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk₀
    by_cases hk : k ∈ U
    · have hkc : k ∉ Uᶜ := fun h => h hk
      have hr : 0 < root k := Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk₀))
      simp only [Pi.add_apply, g, q, low, high, weightedAmp, toAmp,
        indicator_of_mem hk, indicator_of_notMem hkc, zero_smul, add_zero]
      exact (smul_inv_smul₀ hr.ne' (f k)).symm
    · have hkc : k ∈ Uᶜ := hk
      simp [g, q, low, high, weightedAmp, xWeight, hk, hkc, inv_smul_smul₀ (hBracket k).ne']
  have hg := weighted_amp_of_bound hAmp hLow (mul_nonneg hA.le hl₀.le) hLowBound
  have hq := weighted_amp_of_bound hf hHigh (inv_nonneg.mpr hρ.le) hHighBound
  have hgNorm : normAmp g ≤ (η / 2) * l := by
    calc
      _ ≤ (A * l) * normAmp (toAmp c f) :=
        normAmp_weighted_le hAmp hLow (mul_nonneg hA.le hl₀.le) hLowBound
      _ ≤ (A * l) * ε := mul_le_mul_of_nonneg_left hSmall (mul_nonneg hA.le hl₀.le)
      _ = (η / 2) * l := by
        dsimp [ε]
        field_simp
  have hqNorm : normAmp q ≤ (η / 2) * l := by
    calc
      _ ≤ ρ⁻¹ * xNorm 1 f :=
        normAmp_weighted_le hf hHigh (inv_nonneg.mpr hρ.le) hHighBound
      _ ≤ ρ⁻¹ * (M * l ^ 3) := mul_le_mul_of_nonneg_left hNorm (inv_nonneg.mpr hρ.le)
      _ = (M / D) * l := by
        dsimp [ρ]
        field_simp
      _ ≤ (η / 2) * l := mul_le_mul_of_nonneg_right hHighBudget hl₀.le
  rw [norm_congr hSplit]
  linarith only [normAmp_add_le hg hq, hgNorm, hqNorm]

end QG.Scalar.Fields
