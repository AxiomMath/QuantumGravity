import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkEnergyRow

/-! Cartesian left marginals for the energy-normalized original mark. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

private theorem integrate_energyNormalized_left_test (A : CollisionData) (c : Constants)
    {C : ℝ} (hrow : ∀ P ∈ futureCone, ∀ u : Angle, ∀ i j : Axis,
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k *
          (energyNormalizedOriginalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) i j)^2)
        ∂phaseTwo) ≤ ENNReal.ofReal C)
    (i j : Axis) {F : Shell 2 → ℝ≥0∞} (hF : Measurable F)
    (hfin : ∀ p, F p ≠ ⊤) :
    (∫⁻ z, ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1 z.2 i j)^2) * F z.1
      ∂conservingMeasure 2 3) ≤
      (ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * ENNReal.ofReal C) *
        ∫⁻ p, F p ∂pairSpectral := by
  let g := fun z : Shell 2 × Shell 3 =>
    ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1 z.2 i j)^2) * F z.1
  have hg : Measurable g := ((measurable_energyNormalizedOriginalMark A c i j).pow_const 2).ennreal_ofReal.mul
    (hF.comp measurable_fst)
  have hrestrict : (∫⁻ z, g z ∂conservingMeasure 2 3) =
      ∫⁻ z in pairTripleBranch, g z ∂conservingMeasure 2 3 := by
    rw [← lintegral_indicator isOpen_pairTripleBranch.measurableSet]
    apply lintegral_congr_ae
    filter_upwards [ae_originalMark_eq_zero_off_pairTripleBranch A c i j] with z hz
    by_cases hs : z ∈ pairTripleBranch
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs]
      simp [g, energyNormalizedOriginalMark, hz hs]
  change (∫⁻ z, g z ∂conservingMeasure 2 3) ≤ _
  rw [hrestrict, lintegral_conservingMeasure_pairTriple_branch hg, lintegral_pairSpectral hF,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with P hP
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro u
  simp only [pairTripleFibreMap_apply, g]
  let f := F (boostedRestPair P u)
  have hf : f ≠ ⊤ := hfin _
  change (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle, ENNReal.ofReal (legMeasure k) *
    (ENNReal.ofReal ((energyNormalizedOriginalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) i j)^2)
      * f) ∂phaseTwo) ≤ ENNReal.ofReal C * f
  have he (k : Space3) (n : Angle) :
      ENNReal.ofReal (legMeasure k) * (ENNReal.ofReal
        ((energyNormalizedOriginalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) i j)^2) * f) =
      f * ENNReal.ofReal (legMeasure k *
        (energyNormalizedOriginalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) i j)^2) := by
    rw [ENNReal.ofReal_mul (by unfold legMeasure; positivity)]
    ac_rfl
  simp_rw [he, lintegral_const_mul' f _ hf]
  rw [mul_comm (ENNReal.ofReal C)]
  exact mul_le_mul_of_nonneg_left (hrow P hP u i j) (by positivity)

/-- With the kernel squared, the incoming spectral marginal has a finite
uniform density bound. The bounded test formulation suffices for measuring sets. -/
theorem exists_energyNormalized_left_squared_spectral_bound (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i j : Axis, ∀ F : Shell 2 → ℝ≥0∞, Measurable F →
      (∀ p, F p ≠ ⊤) →
      (∫⁻ z, ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1 z.2 i j)^2) * F z.1
        ∂conservingMeasure 2 3) ≤ C * ∫⁻ p, F p ∂pairSpectral := by
  obtain ⟨C, _, hC⟩ := exists_energyNormalized_originalMark_square_row_bound A c hA
  refine ⟨ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * ENNReal.ofReal C, by finiteness, ?_⟩
  exact fun i j F hF hf => integrate_energyNormalized_left_test A c hC i j hF hf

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

private def energyNormalizedOriginalMarkLeftWeight (A : CollisionData) (c : Constants) (i j : Axis)
    (z : Shell 2 × Shell 3) : ℝ≥0∞ :=
  ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1 z.2 i j)^2) * ‖jac c z.1‖ₑ ^ 2

/-- The incoming Cartesian marginal of the squared energy-normalized kernel is uniformly bounded. -/
theorem exists_energyNormalized_originalMark_cartesian_left_bound (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (∀ i j : Axis, ((conservingMeasure 2 3).withDensity
          (fun z => ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1 z.2 i j)^2) *
            ‖jac c z.1‖ₑ ^ 2)).map
          (fun z => c.hbar⁻¹ • z.1) ≤ C • volume) := by
  obtain ⟨C, hC, hleft⟩ := exists_energyNormalized_left_squared_spectral_bound A c hA
  refine ⟨C * spectralJacBound c 2, ENNReal.mul_ne_top hC (spectralJacBound_ne_top c 2), ?_⟩
  intro i j
  change ((conservingMeasure 2 3).withDensity (energyNormalizedOriginalMarkLeftWeight A c i j)).map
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
  have he : (∫⁻ z in (toCartesianShell c ∘ Prod.fst) ⁻¹' S, energyNormalizedOriginalMarkLeftWeight A c i j z
      ∂conservingMeasure 2 3) =
    ∫⁻ z, ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1 z.2 i j)^2) * F z.1 ∂conservingMeasure 2 3 := by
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

private theorem preserve_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X → Y} (he : MeasurePreserving e μ ν)
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving e (μ.withDensity (w ∘ e)) (ν.withDensity w) := by
  refine ⟨he.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf he.measurable]
  change (∫⁻ x, (f ∘ e) x ∂μ.withDensity (w ∘ e)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp he.measurable) (hf.comp he.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hw hf]
  exact he.lintegral_comp (hw.mul hf)

/-- The incoming normalized bound holds with the same constant for every marked position. -/
theorem exists_energyNormalized_originalMark_all_slot_cartesian_left_bound
    (A : CollisionData) (c : Constants) (hA : A.ratio = ratio) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ a : Fin 3, ∀ i j : Axis,
      ((conservingMeasure 2 3).withDensity
        (fun z => ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1
          (z.2 ∘ markedOutputPermutation a) i j)^2) * ‖jac c z.1‖ₑ ^ 2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤ C • volume := by
  obtain ⟨C, hC, hL⟩ := exists_energyNormalized_originalMark_cartesian_left_bound A c hA
  refine ⟨C, hC, ?_⟩
  intro a i j
  let μ := conservingMeasure 2 3
  let e (z : Shell 2 × Shell 3) := (z.1, z.2 ∘ markedOutputPermutation a)
  let l (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.1
  have he : MeasurePreserving e μ μ :=
    conservation_permute_preserving (conservingMeasure_spec 2 3) (Equiv.refl (Fin 2))
      (markedOutputPermutation a)
  have hl : Measurable l := (measurable_const_smul _).comp measurable_fst
  let w (z : Shell 2 × Shell 3) := ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1 z.2 i j)^2) *
    ‖jac c z.1‖ₑ^2
  have hw : Measurable w := by
    have hm := measurable_energyNormalizedOriginalMark A c i j
    unfold w jac
    fun_prop
  change (μ.withDensity (w ∘ e)).map l ≤ _
  rw [← show l ∘ e = l from rfl, ← Measure.map_map hl he.measurable,
    (preserve_withDensity he hw).map_eq]
  exact hL i j

end QG.Scalar.Scattering
