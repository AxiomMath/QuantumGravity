import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBoseMenu

/-! The exact calibrated kinetic target and the bounds retained under dilation. -/

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory

namespace QG.Scalar.Binding.PressureFillingCalibratedCollars

open PressureFillingBinMenu (RadialProfile)
open PressureFillingPhysicalBoseMenu (radialBands)

variable {radius : Radius}

/-- For a positive filling scale the exact kinetic lower endpoint is positive,
strictly below the target, and gives the scale-independent dilation cap. -/
theorem calibrated_kinetic_interval (p : Body.Calibration radius) {A lower : ℝ}
    (hA : 0 < A) (hLower : 0 < lower) (hUpper : lower < 1) :
    let K := oneDatePrefilterScale p A
    let lo := lower * K ^ 4 / A
    let target := K ^ 4 / A
    0 < K ∧ 0 < lo ∧ lo < target ∧ target / lo = lower⁻¹ := by
  dsimp only
  let K := oneDatePrefilterScale p A
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hA p.price.1) _
  change 0 < K ∧ 0 < lower * K ^ 4 / A ∧
    lower * K ^ 4 / A < K ^ 4 / A ∧ (K ^ 4 / A) / (lower * K ^ 4 / A) = lower⁻¹
  refine ⟨hK, div_pos (mul_pos hLower (pow_pos hK _)) hA, ?_, ?_⟩
  · apply (div_lt_div_iff_of_pos_right hA).mpr
    simpa only [one_mul] using mul_lt_mul_of_pos_right hUpper (pow_pos hK 4)
  · field_simp [hA.ne', hLower.ne', hK.ne']

/-- The attained kinetic target has the original soft charge at price `A`. -/
theorem calibrated_target_charge (p : Body.Calibration radius) {A : ℝ} (hA : 0 < A) :
    Body.charge p false (A * ((oneDatePrefilterScale p A) ^ 4 / A)) = A := by
  rw [mul_div_cancel₀ _ hA.ne']
  exact (oneDate_prefilterScale_normalization p hA).2.2

/-- Any window with the prescribed positive power lower bound on `A * σ`
eventually meets the attained-range smallness requirement, uniformly over
all such widths. -/
theorem eventually_attained_small (p : Body.Calibration radius) {lower δ M : ℝ}
    (hLower : 0 < lower) (hUpper : lower < 1) (hδ : 0 < δ) :
    ∀ᶠ A : ℝ in atTop, ∀ σ : ℝ,
      let K := oneDatePrefilterScale p A
      let lo := lower * K ^ 4 / A
      let target := K ^ 4 / A
      K ^ δ ≤ A * σ →
        2 * (2 * Real.sqrt ((target / lo) ^ 2 * M) / (A * σ)) < 1 := by
  have hTop : Tendsto (fun A : ℝ => (oneDatePrefilterScale p A) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (oneDate_prefilterScale_atTop p)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hTop.eventually_gt_atTop (4 * Real.sqrt (lower⁻¹ ^ 2 * M))] with A hA hLarge
  intro σ K lo target hWidth
  have hRatio : target / lo = lower⁻¹ :=
    (calibrated_kinetic_interval p hA hLower hUpper).2.2.2
  have hPos : 0 < A * σ :=
    (Real.rpow_pos_of_pos (calibrated_kinetic_interval p hA hLower hUpper).1 δ).trans_le hWidth
  rw [hRatio, ← mul_div_assoc]
  apply (div_lt_iff₀ hPos).mpr
  simpa only [show (2 : ℝ) * (2 * Real.sqrt (lower⁻¹ ^ 2 * M)) =
    4 * Real.sqrt (lower⁻¹ ^ 2 * M) by ring, one_mul] using hLarge.trans_le hWidth

/-- The common one-particle frequency scale has exponent `-1/3` in the
body size, with the exact calibration factor. -/
theorem calibrated_leg_scale (p : Body.Calibration radius) {A : ℝ} (hA : 0 < A) :
    oneDatePrefilterScale p A / A = A ^ (-(1 / 3) : ℝ) / p.κ ^ (2 / 3 : ℝ) := by
  rw [oneDatePrefilterScale, Real.div_rpow hA.le p.price.1.le, div_right_comm,
    ← Real.rpow_sub_one hA.ne']
  congr 2
  norm_num

/-- The canonical filling band eventually contains any fixed closed interval
rescaled by the common positive one-particle frequency scale. -/
theorem eventually_fixed_interval_in_filling (p : Body.Calibration radius) {L U : ℝ}
    (hL : 0 < L) (hU : 0 < U) :
    ∀ᶠ A : ℝ in atTop, let K := oneDatePrefilterScale p A
      Icc (L * K / A) (U * K / A) ⊆ Body.filling A := by
  let B := p.κ ^ (2 / 3 : ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos p.price.1 _
  have hLow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 15)).eventually_lt_const
    (div_pos hL hB)
  have hHigh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually_lt_const
    (div_pos hB hU)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLow, hHigh] with A hA hLowA hHighA
  intro K f hf
  have hScale : K / A = A ^ (-(1 / 3) : ℝ) / B := calibrated_leg_scale p hA
  have hLower : A ^ (-(2 / 5) : ℝ) ≤ L * K / A := calc
    _ = A ^ (-(1 / 15) : ℝ) * A ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add hA]
      norm_num
    _ ≤ (L / B) * A ^ (-(1 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_right hLowA.le (by positivity)
    _ = _ := by rw [mul_div_assoc, hScale]; ring
  have hUpper : U * K / A ≤ A ^ (-(1 / 4) : ℝ) := by
    have hPower : A ^ (-(1 / 3) : ℝ) = A ^ (-(1 / 12) : ℝ) * A ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_add hA]
      norm_num
    have hRatio : U * A ^ (-(1 / 12) : ℝ) / B ≤ 1 := by
      rw [div_le_iff₀ hB, one_mul, mul_comm]
      exact ((lt_div_iff₀ hU).mp hHighA).le
    calc
      _ = (U * A ^ (-(1 / 12) : ℝ) / B) * A ^ (-(1 / 4) : ℝ) := by
        rw [mul_div_assoc, hScale, hPower]
        ring
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hRatio
          (Real.rpow_nonneg hA.le (-(1 / 4) : ℝ))
  simpa only [Body.filling, mem_Icc, neg_div] using
    And.intro (hLower.trans hf.1) (hf.2.trans hUpper)

variable {b lower upper entropy : ℝ} {z g : ℝ → ℝ}

/-- All physical bins stay in the filling band after any allowed common
positive momentum dilation, uniformly in the bin and dilation. -/
theorem eventually_dilated_radial_bands_in_filling (p : Body.Calibration radius)
    (D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy) (hLower : 0 < lower) :
    ∀ᶠ A : ℝ in atTop, ∀ s ∈ Icc (1 : ℝ) lower⁻¹, ∀ i f,
      f ∈ radialBands D (oneDatePrefilterScale p A) A i → s * f ∈ Body.filling A := by
  have hHi (i : Fin D.size) : 0 < D.hi i :=
    (D.lo_pos i).trans ((D.tag_inside i).1.trans (D.tag_inside i).2)
  have hBins (i : Fin D.size) := eventually_fixed_interval_in_filling p (D.lo_pos i)
    (mul_pos (inv_pos.mpr hLower) (hHi i))
  filter_upwards [eventually_all.mpr hBins, eventually_gt_atTop (0 : ℝ)] with A hBand hA
  intro s hs i f hf
  let K := oneDatePrefilterScale p A
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hA p.price.1) _
  have hfPos : 0 < f := (div_pos (mul_pos (D.lo_pos i) hK) hA).trans hf.1
  refine hBand i ⟨hf.1.le.trans (le_mul_of_one_le_left hfPos.le hs.1), ?_⟩
  calc
    s * f ≤ lower⁻¹ * f := mul_le_mul_of_nonneg_right hs.2 hfPos.le
    _ ≤ lower⁻¹ * (D.hi i * K / A) := mul_le_mul_of_nonneg_left hf.2.le (inv_nonneg.mpr hLower.le)
    _ = _ := by ring

/-- For each point of the physical radial profile, every actual dilated
one-particle momentum lies in the canonical filling band. -/
theorem eventually_dilated_radial_profile_in_filling {c : Constants} (p : Body.Calibration radius)
    (D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy)
    (ξ : ℝ) (hLower : 0 < lower) :
    ∀ᶠ A : ℝ in atTop, ∀ s ∈ Icc (1 : ℝ) lower⁻¹, ∀ n (k : Shell n),
      RadialProfile c (radialBands D (oneDatePrefilterScale p A) A)
        (oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p A)) n k →
      ∀ j, frequency c ((s • k) j) ∈ Body.filling A := by
  filter_upwards [eventually_dilated_radial_bands_in_filling p D hLower] with A hBand
  intro s hs n k hProfile j
  obtain ⟨i, hi⟩ := hProfile.2.1 j
  have hsPos : 0 < s := zero_lt_one.trans_le hs.1
  have hFrequency : frequency c ((s • k) j) = s * frequency c (k j) := by
    change c.length * ‖s • k j‖ = s * (c.length * ‖k j‖)
    rw [norm_smul, Real.norm_of_nonneg hsPos.le]
    ring
  rw [hFrequency]
  exact hBand s hs i _ hi

/-- The filling-band consequence in the pulled-back support predicate of
the attained-range theorem. -/
theorem eventually_pulled_radial_profile_in_filling {c : Constants} (p : Body.Calibration radius)
    (D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy)
    (ξ : ℝ) (hLower : 0 < lower) :
    ∀ᶠ A : ℝ in atTop, ∀ s ∈ Icc (1 : ℝ) lower⁻¹, ∀ n (k : Shell n),
      RadialProfile c (radialBands D (oneDatePrefilterScale p A) A)
        (oneDatePrefilterPopulation D ξ (oneDatePrefilterScale p A)) n (s⁻¹ • k) →
      ∀ j, frequency c (k j) ∈ Body.filling A := by
  filter_upwards [eventually_dilated_radial_profile_in_filling (c := c) p D ξ hLower] with A hBand
  intro s hs n k hProfile j
  have hsPos : 0 < s := zero_lt_one.trans_le hs.1
  simpa only [smul_smul, mul_inv_cancel₀ hsPos.ne', one_smul] using
    hBand s hs n (s⁻¹ • k) hProfile j

end QG.Scalar.Binding.PressureFillingCalibratedCollars
