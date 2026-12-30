import QG.Scalar.Scattering.Collision.Occupation.AddedMarkEnergyRow
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCartesianMarginals

/-! Cartesian marginal estimates for the energy-normalized added mark.
Only the left marginal uses the scattering estimate. The right
marginal is a property of the regular pair–triple chart. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

private theorem integrate_energyNormalizedAddedMark_left_test (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (hrow : ∀ P ∈ futureCone, ∀ (u : Angle) (i : Spins 2) (j : Spins 3),
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k *
          ‖energyNormalizedAddedMark A c (boostedRestPair P u)
            (markedTripleAtTotal P k n) 2 i j‖^2) ∂phaseTwo) ≤ R)
    (i : Spins 2) (j : Spins 3) {F : Shell 2 → ℝ≥0∞} (hF : Measurable F)
    (hfin : ∀ p, F p ≠ ⊤) :
    (∫⁻ z, ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 2 i j‖^2) * F z.1
      ∂conservingMeasure 2 3) ≤
      (ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * R) * ∫⁻ p, F p ∂pairSpectral := by
  let g := fun z : Shell 2 × Shell 3 =>
    ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 2 i j‖^2) * F z.1
  have hg : Measurable g := ((measurable_energyNormalizedAddedMark A c 2 i j).norm.pow_const 2).ennreal_ofReal.mul
    (hF.comp measurable_fst)
  have hrestrict : (∫⁻ z, g z ∂conservingMeasure 2 3) =
      ∫⁻ z in pairTripleBranch, g z ∂conservingMeasure 2 3 := by
    rw [← lintegral_indicator isOpen_pairTripleBranch.measurableSet]
    apply lintegral_congr_ae
    filter_upwards [ae_addedMarkSlot_two_eq_zero_off_branch A c hA i j] with z hz
    by_cases hs : z ∈ pairTripleBranch
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs]
      simp [g, energyNormalizedAddedMark, hz hs]
  change (∫⁻ z, g z ∂conservingMeasure 2 3) ≤ _
  rw [hrestrict, lintegral_conservingMeasure_pairTriple_branch hg, lintegral_pairSpectral hF,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← lintegral_const_mul' _ _ hR]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with P hP
  rw [← lintegral_const_mul' _ _ hR]
  apply lintegral_mono
  intro u
  simp only [pairTripleFibreMap_apply, g]
  let f := F (boostedRestPair P u)
  have hf : f ≠ ⊤ := hfin _
  change (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle, ENNReal.ofReal (legMeasure k) *
    (ENNReal.ofReal (‖energyNormalizedAddedMark A c (boostedRestPair P u)
      (markedTripleAtTotal P k n) 2 i j‖^2) * f) ∂phaseTwo) ≤ R * f
  have he (k : Space3) (n : Angle) :
      ENNReal.ofReal (legMeasure k) * (ENNReal.ofReal
        (‖energyNormalizedAddedMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j‖^2) * f) =
      f * ENNReal.ofReal (legMeasure k *
        ‖energyNormalizedAddedMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j‖^2) := by
    rw [ENNReal.ofReal_mul (by unfold legMeasure; positivity)]
    ac_rfl
  simp_rw [he, lintegral_const_mul' f _ hf]
  rw [mul_comm R]
  exact mul_le_mul_of_nonneg_left (hrow P hP u i j) (by positivity)

theorem exists_energyNormalizedAddedMark_left_squared_spectral_bound (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (i : Spins 2) (j : Spins 3) (F : Shell 2 → ℝ≥0∞), Measurable F →
      (∀ p, F p ≠ ⊤) →
      (∫⁻ z, ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 2 i j‖^2) * F z.1
        ∂conservingMeasure 2 3) ≤ C * ∫⁻ p, F p ∂pairSpectral := by
  obtain ⟨R, hR, hrow⟩ := exists_energyNormalizedAddedMark_square_row_bound c
  refine ⟨ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * R, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR, ?_⟩
  exact fun i j F hF hf => integrate_energyNormalizedAddedMark_left_test A c hA hR
    (hrow A hA) i j hF hf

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

private def normalizedAddedMarkLeftWeight (A : CollisionData) (c : Constants)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) (z : Shell 2 × Shell 3) : ℝ≥0∞ :=
  ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 a i j‖^2) * ‖jac c z.1‖ₑ ^ 2

private theorem exists_normalizedAddedMark_cartesian_left_last (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (i : Spins 2) (j : Spins 3),
      ((conservingMeasure 2 3).withDensity (normalizedAddedMarkLeftWeight A c 2 i j)).map
        (toCartesianShell c ∘ Prod.fst) ≤ C • volume := by
  obtain ⟨C, hC, hleft⟩ := exists_energyNormalizedAddedMark_left_squared_spectral_bound A c hA
  refine ⟨C * spectralJacBound c 2, ENNReal.mul_ne_top hC (spectralJacBound_ne_top c 2), ?_⟩
  intro i j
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
  have he : (∫⁻ z in (toCartesianShell c ∘ Prod.fst) ⁻¹' S,
      normalizedAddedMarkLeftWeight A c 2 i j z ∂conservingMeasure 2 3) =
    ∫⁻ z, ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 2 i j‖^2) * F z.1
      ∂conservingMeasure 2 3 := by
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

theorem exists_normalizedAddedMark_all_slot_cartesian_left_bound (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : Fin 3) (i : Spins 2) (j : Spins 3),
      ((conservingMeasure 2 3).withDensity
        (fun z => ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 a i j‖^2) *
          ‖jac c z.1‖ₑ^2)).map (fun z => c.hbar⁻¹ • z.1) ≤ C • volume := by
  obtain ⟨C, hC, hL⟩ := exists_normalizedAddedMark_cartesian_left_last A c hA
  refine ⟨C, hC, ?_⟩
  intro a i j
  let μ := conservingMeasure 2 3
  let σ := markedOutputPermutation a
  let e (z : Shell 2 × Shell 3) := (z.1, z.2 ∘ σ)
  let l (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.1
  let w := normalizedAddedMarkLeftWeight A c 2 i (j ∘ σ)
  have he : MeasurePreserving e μ μ :=
    conservation_permute_preserving (conservingMeasure_spec 2 3) (Equiv.refl (Fin 2)) σ
  have hl : Measurable l := (measurable_const_smul _).comp measurable_fst
  have hw : Measurable w := by
    unfold w normalizedAddedMarkLeftWeight
    exact ((measurable_energyNormalizedAddedMark A c 2 i (j ∘ σ)).norm.pow_const 2).ennreal_ofReal.mul
      (by unfold jac; fun_prop)
  have hwcomp : normalizedAddedMarkLeftWeight A c a i j = w ∘ e := by
    funext z
    simp only [w, e, normalizedAddedMarkLeftWeight, Function.comp_apply, σ, energyNormalizedAddedMark_output_permute]
  change (μ.withDensity (normalizedAddedMarkLeftWeight A c a i j)).map l ≤ _
  rw [hwcomp, ← show l ∘ e = l from rfl, ← Measure.map_map hl he.measurable,
    (preserve_withDensity he hw).map_eq]
  exact hL i (j ∘ σ)

private def addedMarkChartRightWeight (c : Constants) (z : Shell 2 × Shell 3) : ℝ≥0∞ :=
  ‖jac c z.2‖ₑ ^ 2

private theorem exists_marked_chart_cartesian_right_last (c : Constants) :
    ∃ E : ℝ≥0∞, E ≠ ⊤ ∧
      (((conservingMeasure 2 3).restrict pairTripleBranch).withDensity
        (fun z => ‖jac c z.2‖ₑ ^ 2)).map (fun z => c.hbar⁻¹ • z.2) ≤ E • volume := by
  let α := ENNReal.ofReal (((2 * Real.pi)^4)⁻¹)
  have hAng : phaseTwo univ ≠ ⊤ := by
    have : IsFiniteMeasure phaseTwo := by
      unfold phaseTwo solid
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    exact measure_ne_top _ _
  refine ⟨(α * phaseTwo univ) * spectralJacBound c 3,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAng)
       (spectralJacBound_ne_top c 3), ?_⟩
  change (((conservingMeasure 2 3).restrict pairTripleBranch).withDensity
      (addedMarkChartRightWeight c)).map (toCartesianShell c ∘ Prod.snd) ≤ _
  refine Measure.le_iff.mpr fun S hS => ?_
  have hcart : Measurable (toCartesianShell c (r := 3)) := measurable_const_smul _
  let T := toCartesianShell c ⁻¹' S
  have hT : MeasurableSet T := hcart hS
  let F : Shell 3 → ℝ≥0∞ := T.indicator (fun p => ‖jac c p‖ₑ ^ 2)
  have hF : Measurable F := by unfold F jac; fun_prop
  rw [Measure.map_apply (hcart.comp measurable_snd) hS,
    withDensity_apply _ ((hcart.comp measurable_snd) hS), Measure.smul_apply, smul_eq_mul]
  have he : (∫⁻ z in (toCartesianShell c ∘ Prod.snd) ⁻¹' S, addedMarkChartRightWeight c z
      ∂(conservingMeasure 2 3).restrict pairTripleBranch) =
    ∫⁻ z in pairTripleBranch, F z.2 ∂conservingMeasure 2 3 := by
    rw [← lintegral_indicator ((hcart.comp measurable_snd) hS)]
    rfl
  rw [he, mul_assoc (α * phaseTwo univ)]
  refine (originalMark_right_chart_spectral_bound hF).trans ?_
  exact mul_le_mul_of_nonneg_left (jac_indicator_integral_le (U := tripleHardTimelike) c S hS)
    (by positivity)

private theorem jac_perm (c : Constants) {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Shell n) :
    jac c (q ∘ σ) = jac c q := by
  unfold jac
  exact Equiv.prod_comp σ (fun i => Real.sqrt ((2 * Real.pi)^3 * 2 * ‖q i‖ / c.hbar^3))

theorem exists_marked_chart_all_slot_cartesian_right (c : Constants) :
    ∃ E : ℝ≥0∞, E ≠ ⊤ ∧ ∀ a : Fin 3,
      (((conservingMeasure 2 3).restrict (pairTripleBranchAt a)).withDensity
        (fun z => ‖jac c z.2‖ₑ ^ 2)).map (fun z => c.hbar⁻¹ • z.2) ≤ E • volume := by
  obtain ⟨D, hD, hR⟩ := exists_marked_chart_cartesian_right_last c
  refine ⟨D, hD, fun a => ?_⟩
  let μ := conservingMeasure 2 3
  let σ := markedOutputPermutation a
  let η (q : Shell 3) := q ∘ σ
  let θ (q : Shell 3) := q ∘ σ.symm
  let e (z : Shell 2 × Shell 3) := (z.1, η z.2)
  let r (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.2
  have he : MeasurePreserving e μ μ :=
    conservation_permute_preserving (conservingMeasure_spec 2 3) (Equiv.refl (Fin 2)) σ
  have hθ : MeasurePreserving θ volume volume := by
    have h := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => Space3) σ
    have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => Space3) σ) = θ := by
      funext q i
      have H := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 => Space3) σ q (σ.symm i)
      rwa [Equiv.apply_symm_apply] at H
    rwa [heq] at h
  have hr : Measurable r := (measurable_const_smul _).comp measurable_snd
  let w (z : Shell 2 × Shell 3) := ‖jac c z.2‖ₑ^2
  have hw : Measurable w := by unfold w jac; fun_prop
  have hwe : w ∘ e = w := by
    funext z
    simp only [w, e, η, Function.comp_apply, jac_perm]
  have he' : MeasurePreserving e (μ.restrict (pairTripleBranchAt a))
      (μ.restrict pairTripleBranch) := by
    refine ⟨he.measurable, ?_⟩
    change (μ.restrict (e ⁻¹' pairTripleBranch)).map e = _
    rw [← Measure.restrict_map he.measurable isOpen_pairTripleBranch.measurableSet, he.map_eq]
  have hE : MeasurePreserving e ((μ.restrict (pairTripleBranchAt a)).withDensity w)
      ((μ.restrict pairTripleBranch).withDensity w) := by
    simpa only [hwe] using preserve_withDensity he' hw
  have hcomp : θ ∘ r ∘ e = r := by
    funext z
    funext j
    simp only [θ, r, e, η, Function.comp_apply, Pi.smul_apply, Equiv.apply_symm_apply]
  change ((μ.restrict (pairTripleBranchAt a)).withDensity w).map r ≤ _
  rw [← hcomp, ← Measure.map_map hθ.measurable (hr.comp he.measurable),
    ← Measure.map_map hr he.measurable, hE.map_eq]
  refine (Measure.map_mono hR hθ.measurable).trans_eq ?_
  rw [Measure.map_smul _ hθ.measurable.aemeasurable, hθ.map_eq]

end QG.Scalar.Scattering
