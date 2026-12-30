import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCalibratedCollars
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRescaledFilling

/-! The same radial occupation profile under comparable physical scales. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory

namespace QG.Scalar.Binding.PressureFillingComparableBands

open PressureFillingBinMenu (RadialProfile)
open PressureFillingPhysicalBoseMenu (radialBands)

variable {radius : Radius} {c : Constants}

private theorem pow_endpoints {a s t u : ℝ} (ha : 0 < a) (hs : 0 < s) (htu : t * u = -1) :
    (a * s ^ t) ^ u = a ^ u / s := by
  rw [Real.mul_rpow ha.le (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le, htu,
    Real.rpow_neg_one, div_eq_mul_inv]

/-- Compact ranges of positive size ratios and dilation factors preserve
every actual leg in the physical filling band on the scaled shell. -/
theorem eventually_comparable_dilated_profile_in_filling (p : Body.Calibration radius)
    {b lower upper entropy ξ : ℝ} {z g : ℝ → ℝ}
    (D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy)
    {γ Γ l u : ℝ} (hγ : 0 < γ) (hΓ : 0 < Γ) (hl : 0 < l) (hu : 0 < u) :
    ∀ᶠ A : ℝ in atTop, ∀ a ∈ Icc (γ * A) (Γ * A), ∀ s ∈ Icc l u, ∀ n (k : Shell n),
      RadialProfile c (radialBands D (oneDatePrefilterScale p A) A)
        (oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p A)) n (s⁻¹ • k) →
      ∀ j, frequency c (k j) ∈ Body.filling a := by
  have hBands {t : ℝ} (ht : 0 ≤ t) :
      ∀ᶠ A : ℝ in atTop, ∀ a ∈ Icc (γ * A) (Γ * A), ∀ s ∈ Icc l u, ∀ i,
        radialBands D (oneDatePrefilterScale p A) A i ⊆ Body.filling (a * s ^ t) := by
    filter_upwards [oneDate_prefilter_bands_in_rescaled_filling p D
      (mul_pos hγ (Real.rpow_pos_of_pos hl t)) (mul_pos hΓ (Real.rpow_pos_of_pos hu t)),
      eventually_gt_atTop (0 : ℝ)] with A hBand hA
    intro a ha s hs i
    have ha' : 0 < a := (mul_pos hγ hA).trans_le ha.1
    have hl' : 0 ≤ l ^ t := Real.rpow_nonneg hl.le _
    have hs' : 0 < s := hl.trans_le hs.1
    apply hBand (a * s ^ t) _ i
    constructor
    · calc
        _ = (γ * A) * l ^ t := by ring
        _ ≤ _ := mul_le_mul ha.1 (Real.rpow_le_rpow hl.le hs.1 ht) hl' ha'.le
    · calc
        _ ≤ (Γ * A) * u ^ t :=
          mul_le_mul ha.2 (Real.rpow_le_rpow hs'.le hs.2 ht) (Real.rpow_nonneg hs'.le _) (by positivity)
        _ = _ := by ring
  filter_upwards [hBands (show 0 ≤ (5 / 2 : ℝ) by norm_num),
    hBands (show 0 ≤ (4 : ℝ) by norm_num), eventually_gt_atTop (0 : ℝ)] with A hLower hUpper hA
  intro a ha s hs n k hProfile j
  have ha' : 0 < a := (mul_pos hγ hA).trans_le ha.1
  have hs' : 0 < s := hl.trans_le hs.1
  obtain ⟨i, hi⟩ := hProfile.2.1 j
  have hL := (hLower a ha s hs i hi).1
  have hU := (hUpper a ha s hs i hi).2
  have hAct : frequency c ((s⁻¹ • k) j) = frequency c (k j) / s := by
    change c.length * ‖s⁻¹ • k j‖ = c.length * ‖k j‖ / s
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs'.le), div_eq_mul_inv]
    ring
  rw [pow_endpoints ha' hs' (t := 5 / 2) (u := -2 / 5) (by norm_num), hAct] at hL
  rw [pow_endpoints ha' hs' (t := 4) (u := -1 / 4) (by norm_num), hAct] at hU
  exact ⟨(div_le_div_iff_of_pos_right hs').mp hL, (div_le_div_iff_of_pos_right hs').mp hU⟩

end QG.Scalar.Binding.PressureFillingComparableBands
