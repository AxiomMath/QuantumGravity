import QG.Scalar.Scattering.Collision.Occupation.PairTripleMarginals

/-! Cartesian weighted marginals for asymmetric Young's inequality in the marked transition. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private def toCartesianShell (c : Constants) {r : ℕ} (p : Shell r) : Shell r := c.hbar⁻¹ • p

private def spectralJacBound (c : Constants) (r : ℕ) :=
  ENNReal.ofReal ((2 * Real.pi)^4 * ((c.hbar ^ 3)⁻¹)^r) *
    ENNReal.ofReal |(c.hbar⁻¹ ^ Module.finrank ℝ (Shell r))⁻¹|

private theorem spectralJacBound_ne_top (c : Constants) (r : ℕ) : spectralJacBound c r ≠ ⊤ := by
  unfold spectralJacBound
  finiteness

private theorem shellJacSquare_bound (c : Constants) {r : ℕ} (p : Shell r) :
    (2 * Real.pi)^4 * onShell p * ‖jac c p‖^2 ≤ (2 * Real.pi)^4 * ((c.hbar ^ 3)⁻¹)^r := by
  have hj : 0 ≤ jac c p := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hj]
  unfold jac onShell
  rw [← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ _ : Fin r, (c.hbar ^ 3)⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro i hi
        unfold legMeasure
        positivity
      · intro i hi
        let w := (2 * Real.pi)^3 * 2 * ‖p i‖
        have hw : 0 ≤ w := by unfold w; positivity
        change w⁻¹ * (Real.sqrt (w / c.hbar^3))^2 ≤ (c.hbar^3)⁻¹
        rw [Real.sq_sqrt (div_nonneg hw (pow_nonneg c.quantum.le _))]
        by_cases h : w = 0
        · rw [h, inv_zero, zero_mul]
          exact inv_nonneg.mpr (pow_nonneg c.quantum.le _)
        · rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
    _ = _ := by simp

private theorem jac_indicator_integral_le (c : Constants) {r : ℕ} {U : Set (Shell r)}
    (S : Set (Shell r)) (hS : MeasurableSet S) :
    (∫⁻ p, (toCartesianShell c ⁻¹' S).indicator (fun p => ‖jac c p‖ₑ ^ 2) p
      ∂((volume.restrict U).withDensity (fun p => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p)))) ≤
      spectralJacBound c r * volume S := by
  let T := toCartesianShell c ⁻¹' S
  have hcart : Measurable (toCartesianShell c (r := r)) := measurable_const_smul _
  have hT : MeasurableSet T := hcart hS
  have hJ : Measurable (fun p : Shell r => ‖jac c p‖ₑ ^ 2) := by unfold jac; fun_prop
  have hW : Measurable (fun p : Shell r => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  change (∫⁻ p, T.indicator _ p ∂_) ≤ _
  rw [lintegral_indicator hT, setLIntegral_withDensity_eq_setLIntegral_mul _ hW hJ hT]
  calc
    _ ≤ ∫⁻ _ in T, ENNReal.ofReal ((2 * Real.pi)^4 * ((c.hbar ^ 3)⁻¹)^r) ∂volume.restrict U := by
      apply lintegral_mono
      intro p
      dsimp only [Pi.mul_apply]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity : 0 ≤ (2 * Real.pi)^4) (onShell_nonneg p))]
      exact ENNReal.ofReal_le_ofReal (shellJacSquare_bound c p)
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      have hm : (volume.restrict U) T ≤ (volume : Measure (Shell r)) T := Measure.restrict_le_self T
      have hmap : (volume : Measure (Shell r)) T =
          ENNReal.ofReal |(c.hbar⁻¹ ^ Module.finrank ℝ (Shell r))⁻¹| * volume S := by
        rw [← Measure.map_apply hcart hS]
        unfold toCartesianShell
        rw [Measure.map_addHaar_smul volume (inv_ne_zero c.quantum.ne'), Measure.smul_apply,
          smul_eq_mul]
      rw [hmap] at hm
      unfold spectralJacBound
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (by positivity)

private def originalMarkLeftWeight (A : CollisionData) (c : Constants) (i j : Axis)
    (z : Shell 2 × Shell 3) : ℝ≥0∞ :=
  ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2) * ‖jac c z.1‖ₑ ^ 2

private def originalMarkRightWeight (c : Constants) (z : Shell 2 × Shell 3) : ℝ≥0∞ :=
  ‖jac c z.2‖ₑ ^ 2

/-- The squared-left and chart-right Cartesian marginals required by
asymmetric Young's inequality. The estimates do not require an energy cap. -/
theorem exists_originalMark_cartesian_marginal_bounds (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧
      (∀ i j : Axis, ((conservingMeasure 2 3).withDensity
          (fun z => ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2) * ‖jac c z.1‖ₑ ^ 2)).map
          (fun z => c.hbar⁻¹ • z.1) ≤ C • volume) ∧
      (((conservingMeasure 2 3).restrict pairTripleBranch).withDensity
        (fun z => ‖jac c z.2‖ₑ ^ 2)).map (fun z => c.hbar⁻¹ • z.2) ≤ D • volume := by
  obtain ⟨C, hC, hleft⟩ := exists_originalMark_left_squared_spectral_bound A c hA
  let α := ENNReal.ofReal (((2 * Real.pi)^4)⁻¹)
  have hAng : phaseTwo univ ≠ ⊤ := by
    have : IsFiniteMeasure phaseTwo := by
      unfold phaseTwo solid
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    exact measure_ne_top _ _
  refine ⟨C * spectralJacBound c 2, (α * phaseTwo univ) * spectralJacBound c 3,
    ENNReal.mul_ne_top hC (spectralJacBound_ne_top c 2),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAng)
       (spectralJacBound_ne_top c 3), ?_, ?_⟩
  · intro i j
    change ((conservingMeasure 2 3).withDensity (originalMarkLeftWeight A c i j)).map
      (toCartesianShell c ∘ Prod.fst) ≤ _
    refine Measure.le_iff.mpr fun S hS => ?_
    have hcart : Measurable (toCartesianShell c (r := 2)) := measurable_const_smul _
    let T := toCartesianShell c ⁻¹' S
    have hT : MeasurableSet T := hcart hS
    let F : Shell 2 → ℝ≥0∞ := T.indicator (fun p => ‖jac c p‖ₑ ^ 2)
    have hF : Measurable F := by unfold F jac; fun_prop
    have hfin (p : Shell 2) : F p ≠ ⊤ := by
      by_cases h : p ∈ T
      · rw [show F p = _ from indicator_of_mem h _]
        finiteness
      · rw [show F p = 0 from indicator_of_notMem h _]
        exact ENNReal.zero_ne_top
    rw [Measure.map_apply (hcart.comp measurable_fst) hS,
      withDensity_apply _ ((hcart.comp measurable_fst) hS), Measure.smul_apply, smul_eq_mul]
    have he : (∫⁻ z in (toCartesianShell c ∘ Prod.fst) ⁻¹' S, originalMarkLeftWeight A c i j z
        ∂conservingMeasure 2 3) =
      ∫⁻ z, ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2) * F z.1 ∂conservingMeasure 2 3 := by
      rw [← lintegral_indicator ((hcart.comp measurable_fst) hS)]
      refine lintegral_congr fun z => ?_
      by_cases hz : z.1 ∈ T
      · rw [indicator_of_mem (show z ∈ (toCartesianShell c ∘ Prod.fst) ⁻¹' S from hz),
          show F z.1 = _ from indicator_of_mem hz _]
        rfl
      · rw [indicator_of_notMem (show z ∉ (toCartesianShell c ∘ Prod.fst) ⁻¹' S from hz),
          show F z.1 = 0 from indicator_of_notMem hz _, mul_zero]
    rw [he, mul_assoc]
    refine (hleft i j F hF hfin).trans ?_
    exact mul_le_mul_of_nonneg_left (jac_indicator_integral_le (U := pairTimelike) c S hS) (by positivity)
  · change (((conservingMeasure 2 3).restrict pairTripleBranch).withDensity
        (originalMarkRightWeight c)).map (toCartesianShell c ∘ Prod.snd) ≤ _
    refine Measure.le_iff.mpr fun S hS => ?_
    have hcart : Measurable (toCartesianShell c (r := 3)) := measurable_const_smul _
    let T := toCartesianShell c ⁻¹' S
    have hT : MeasurableSet T := hcart hS
    let F : Shell 3 → ℝ≥0∞ := T.indicator (fun p => ‖jac c p‖ₑ ^ 2)
    have hF : Measurable F := by unfold F jac; fun_prop
    rw [Measure.map_apply (hcart.comp measurable_snd) hS,
      withDensity_apply _ ((hcart.comp measurable_snd) hS), Measure.smul_apply, smul_eq_mul]
    have he : (∫⁻ z in (toCartesianShell c ∘ Prod.snd) ⁻¹' S, originalMarkRightWeight c z
        ∂(conservingMeasure 2 3).restrict pairTripleBranch) =
      ∫⁻ z in pairTripleBranch, F z.2 ∂conservingMeasure 2 3 := by
      rw [← lintegral_indicator ((hcart.comp measurable_snd) hS)]
      rfl
    rw [he, mul_assoc (α * phaseTwo univ)]
    refine (originalMark_right_chart_spectral_bound hF).trans ?_
    exact mul_le_mul_of_nonneg_left (jac_indicator_integral_le (U := tripleHardTimelike) c S hS)
      (by positivity)

end QG.Scalar.Scattering
