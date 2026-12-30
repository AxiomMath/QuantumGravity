import QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable
import QG.Scalar.Scattering.LowerClock.LowerClockMarkedBandRows
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkCartesian

/-! Transfer of a squared marked row to the Cartesian incoming marginal. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

local notation "chartNormalization" => ENNReal.ofReal (((2 * Real.pi)^4)⁻¹)

open private spectralJacBound jac_indicator_integral_le spectralJacBound_ne_top
  from QG.Scalar.Scattering.Collision.Occupation.AddedMarkCartesian
open private preserve_withDensity from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkEnergyMarginal

private theorem originalDistance_cyclic (p : Shell 2) (q : Shell 3) (a : Fin 3) :
    originalDistance p (q ∘ markedOutputPermutation a) 2 = originalDistance p q a := by
  unfold originalDistance originalCos
  simp only [Function.comp_apply, markedOutputPermutation_two,
    show (2 : Fin 3) + 1 = 0 by decide, markedOutputPermutation_zero]

private theorem hardDistance_cyclic (p : Shell 2) (q : Shell 3) (a : Fin 3) :
    hardDistance p (q ∘ markedOutputPermutation a) 2 = hardDistance p q a := by
  let σ := markedOutputPermutation a
  have hσ : σ 2 = a := markedOutputPermutation_two a
  have hmem (i : Fin 2) (j : Fin 3) (a : Fin 3) : (i,j) ∈ hardPairs a ↔ j ≠ a := by
    simp [hardPairs]
  have hf (i : Fin 2) (j : Fin 3) :
      hardGap p (q ∘ σ) i j = hardGap p q i (σ j) := rfl
  unfold hardDistance
  apply le_antisymm
  · apply Finset.le_inf'
    rintro ⟨i, j⟩ hij
    have hmem' : (i, σ.symm j) ∈ hardPairs 2 := (hmem _ _ _).2 fun h =>
      (hmem _ _ _).1 hij (by rw [← hσ, ← h, σ.apply_symm_apply])
    refine (Finset.inf'_le _ hmem').trans_eq ?_
    rw [hf, σ.apply_symm_apply]
  · apply Finset.le_inf'
    rintro ⟨i, j⟩ hij
    have hmem' : (i, σ j) ∈ hardPairs a := (hmem _ _ _).2 fun h =>
      (hmem _ _ _).1 hij (σ.injective (h.trans hσ.symm))
    refine (Finset.inf'_le _ hmem').trans_eq ?_
    rw [hf]

private theorem pairMass_le_energy {P : Four} (hP : P ∈ futureCone) :
    invariantMass P ≤ P.1 := by
  have he : 0 < P.1 := (norm_nonneg _).trans_lt hP
  apply (sq_le_sq₀ (invariantMass_pos_of_future P hP).le he.le).1
  rw [invariantMass_sq_of_future P hP]
  exact sub_le_self _ (sq_nonneg _)

private theorem mark_squared_cartesian_left_of_row (c : Constants) (D : ℝ)
    (K : Shell 2 × Shell 3 → ℂ) (hK : Measurable K)
    (hzero : ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranch → K z = 0)
    {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (hrow : ∀ P ∈ futureCone, P.1 ≤ D → ∀ a : Angle,
      (∫⁻ l in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure l *
          ‖K (boostedRestPair P a, markedTripleAtTotal P l n)‖^2) ∂phaseTwo) ≤ R) :
    let U := {z : Shell 2 × Shell 3 | (total z.1).1 ≤ D}
    (((conservingMeasure 2 3).restrict U).withDensity
      (fun z => ENNReal.ofReal (‖K z‖^2) * ‖jac c z.1‖ₑ^2)).map
      (fun z => c.hbar⁻¹ • z.1) ≤
      (chartNormalization * R * spectralJacBound c 2) • volume := by
  intro U
  let l : Shell 2 → Shell 2 := fun p => c.hbar⁻¹ • p
  have hl : Measurable l := measurable_const_smul _
  have hU : MeasurableSet U := measurableSet_le
    (show Measurable (fun z : Shell 2 × Shell 3 => (total z.1).1) from by
      unfold total nullVec; fun_prop) measurable_const
  refine Measure.le_iff.mpr fun S hS => ?_
  let F : Shell 2 → ℝ≥0∞ := (l ⁻¹' S).indicator fun p => ‖jac c p‖ₑ^2
  have hJ : Measurable (fun p : Shell 2 => ‖jac c p‖ₑ^2) := by unfold jac; fun_prop
  have hF : Measurable F := hJ.indicator (hl hS)
  have hFfin (p : Shell 2) : F p ≠ ⊤ := by
    by_cases hp : p ∈ l ⁻¹' S
    · simp only [F, indicator_of_mem hp]
      finiteness
    · simpa only [F, indicator_of_notMem hp] using ENNReal.zero_ne_top
  let g (z : Shell 2 × Shell 3) :=
    U.indicator (fun z => ENNReal.ofReal (‖K z‖^2) * F z.1) z
  have hg : Measurable g := (hK.norm.pow_const 2).ennreal_ofReal.mul
    (hF.comp measurable_fst) |>.indicator hU
  have hleft : (∫⁻ z, g z ∂conservingMeasure 2 3) ≤
      (chartNormalization * R) * ∫⁻ p, F p ∂pairSpectral := by
    have hr : (∫⁻ z, g z ∂conservingMeasure 2 3) = ∫⁻ z in pairTripleBranch, g z ∂conservingMeasure 2 3 := by
      rw [← lintegral_indicator isOpen_pairTripleBranch.measurableSet]
      apply lintegral_congr_ae
      filter_upwards [hzero] with z hz
      by_cases hb : z ∈ pairTripleBranch
      · rw [indicator_of_mem hb]
      · rw [indicator_of_notMem hb]
        by_cases he : z ∈ U <;> simp [g, he, hz hb]
    rw [hr, lintegral_conservingMeasure_pairTriple_branch hg, lintegral_pairSpectral hF, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← lintegral_const_mul' R _ hR]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with P hP
    rw [← lintegral_const_mul' R _ hR]
    apply lintegral_mono
    intro a
    let f := F (boostedRestPair P a)
    have hf : f ≠ ⊤ := hFfin _
    have htot : total (boostedRestPair P a) = P := total_boostedRestPair P hP a
    have hmem (l : Space3) (n : Angle) :
        pairTripleFibreMap (P, a, l, n) ∈ U ↔ P.1 ≤ D := by
      change (total (boostedRestPair P a)).1 ≤ D ↔ _
      rw [htot]
    by_cases he : P.1 ≤ D
    · have hcalc (l : Space3) (n : Angle) :
          ENNReal.ofReal (legMeasure l) * g (pairTripleFibreMap (P, a, l, n)) =
            f * ENNReal.ofReal (legMeasure l *
              ‖K (boostedRestPair P a, markedTripleAtTotal P l n)‖^2) := by
        dsimp only [g]
        rw [indicator_of_mem ((hmem l n).2 he), ENNReal.ofReal_mul (by unfold legMeasure; positivity)]
        simp only [pairTripleFibreMap_apply]
        ac_rfl
      simp_rw [hcalc, lintegral_const_mul' f _ hf]
      rw [mul_comm R]
      exact mul_le_mul_of_nonneg_left (hrow P hP he a) (by positivity)
    · have hz (l : Space3) (n : Angle) : g (pairTripleFibreMap (P, a, l, n)) = 0 :=
        indicator_of_notMem (fun h => he ((hmem l n).1 h)) _
      simp [hz]
  have hleftMap : Measurable (fun z : Shell 2 × Shell 3 => c.hbar⁻¹ • z.1) :=
    hl.comp measurable_fst
  rw [Measure.map_apply hleftMap hS, withDensity_apply _ (hleftMap hS),
    Measure.smul_apply, smul_eq_mul]
  have he : (∫⁻ z in (fun z : Shell 2 × Shell 3 => l z.1) ⁻¹' S,
      ENNReal.ofReal (‖K z‖^2) * ‖jac c z.1‖ₑ^2 ∂(conservingMeasure 2 3).restrict U) =
      ∫⁻ z, g z ∂conservingMeasure 2 3 := by
    rw [← lintegral_indicator (hleftMap hS), ← lintegral_indicator hU]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ U
    · by_cases hT : z.1 ∈ l ⁻¹' S
      · simp only [g, F, indicator_of_mem hz, indicator_of_mem hT,
          indicator_of_mem (show z ∈ (fun z : Shell 2 × Shell 3 => c.hbar⁻¹ • z.1) ⁻¹' S from hT)]
      · simp only [g, F, indicator_of_mem hz, indicator_of_notMem hT, mul_zero,
          indicator_of_notMem
            (show z ∉ (fun z : Shell 2 × Shell 3 => c.hbar⁻¹ • z.1) ⁻¹' S from hT)]
    · simp only [g, indicator_of_notMem hz]
  rw [he, mul_assoc]
  exact hleft.trans (mul_le_mul_of_nonneg_left
    (jac_indicator_integral_le (U := pairTimelike) c S hS) (by positivity))

/-- The incoming Cartesian density of the squared original marked
coefficient is bounded on the common energy cut. -/
theorem lowerClock_originalMark_last_cartesian (d : Data) (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ D ∈ Ioo (0 : ℝ) (c.mass / 2), ∀ (k : ℕ) (i j : Axis),
      let U := {z : Shell 2 × Shell 3 | (total z.1).1 ≤ D}
      let K (z : Shell 2 × Shell 3) := d.angular k (originalDistance z.1 z.2 2) *
        originalMark A c z.1 z.2 2 i j
      (((conservingMeasure 2 3).restrict U).withDensity
        (fun z => ENNReal.ofReal ((K z)^2) * ‖jac c z.1‖ₑ^2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤
        (C * ENNReal.ofReal ((D / c.mass)^5 / ((k : ℝ) + 1)^4)) • volume := by
  obtain ⟨V, hV, hrow⟩ := lowerClock_originalMark_band_square_row d A c hA
  have : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  let F := phaseTwo univ * solid univ
  let C := chartNormalization * spectralJacBound c 2 * ENNReal.ofReal V * F
  have hF : F ≠ ⊤ := by dsimp only [F, solid]; finiteness
  have hC : C ≠ ⊤ := by
    have hJac := spectralJacBound_ne_top c 2
    dsimp only [C]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJac) ENNReal.ofReal_ne_top) hF
  refine ⟨C, hC, ?_⟩
  intro D hD k i j U K
  let R := ENNReal.ofReal (V * (D / c.mass)^5 / ((k : ℝ) + 1)^4) * F
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
  have hK : Measurable (fun z : Shell 2 × Shell 3 => (K z : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (((d.smooth k 0).continuous.measurable.comp (measurable_lowerClock_originalDistance 2)).mul
        (measurable_originalMark A c 2 i j))
  have hzero : ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranch → (K z : ℂ) = 0 := by
    filter_upwards [ae_originalMark_eq_zero_off_pairTripleBranch A c i j] with z hz hn
    simp only [K, hz hn, mul_zero, Complex.ofReal_zero]
  have h := mark_squared_cartesian_left_of_row c D _ hK hzero hR (by
    intro P hP hPD a
    have hmD := (pairMass_le_energy hP).trans hPD
    let t := invariantMass P / c.mass
    have ht : t < 1/2 :=
      (div_le_div_of_nonneg_right hmD (planck_pos c).le).trans_lt
        ((div_lt_iff₀ (planck_pos c)).2 (by linarith [hD.2]))
    have ht₀ : 0 ≤ t := div_nonneg (invariantMass_pos_of_future P hP).le (planck_pos c).le
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine (hrow k P hP ht a i j).trans ?_
    unfold R F
    rw [← mul_assoc]
    gcongr
    exact (planck_pos c).le)
  have he : chartNormalization * R * spectralJacBound c 2 =
      C * ENNReal.ofReal ((D / c.mass)^5 / ((k : ℝ) + 1)^4) := by
    dsimp only [R, C]
    rw [mul_div_assoc, ENNReal.ofReal_mul hV]
    ac_rfl
  simpa only [he, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- The added mark has the same fifth-power laboratory energy gain in its
squared incoming density, with its own physical mass unit. -/
theorem lowerClock_addedMark_last_cartesian (d : Data) (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ D ∈ Ioo (0 : ℝ) c.vertex⁻¹, ∀ (k : ℕ) (i : Spins 2) (j : Spins 3),
      let U := {z : Shell 2 × Shell 3 | (total z.1).1 ≤ D}
      let K (z : Shell 2 × Shell 3) := (d.angular k (hardDistance z.1 z.2 2) : ℂ) *
        addedMarkSlot A c z.1 z.2 2 i j
      (((conservingMeasure 2 3).restrict U).withDensity
        (fun z => ENNReal.ofReal (‖K z‖^2) * ‖jac c z.1‖ₑ^2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤
        (C * ENNReal.ofReal ((c.vertex * D)^5 / ((k : ℝ) + 1)^4)) • volume := by
  obtain ⟨V, hV, hrow⟩ := lowerClock_addedMark_band_square_row d A c hA
  have : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  let F := phaseTwo univ * solid univ
  let C := chartNormalization * spectralJacBound c 2 * ENNReal.ofReal V * F
  have hF : F ≠ ⊤ := by dsimp only [F, solid]; finiteness
  have hC : C ≠ ⊤ := by
    have hJac := spectralJacBound_ne_top c 2
    dsimp only [C]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJac) ENNReal.ofReal_ne_top) hF
  refine ⟨C, hC, ?_⟩
  intro D hD k i j U K
  let R := ENNReal.ofReal (V * (c.vertex * D)^5 / ((k : ℝ) + 1)^4) * F
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
  have hK : Measurable K := (Complex.continuous_ofReal.measurable.comp
    ((d.smooth k 0).continuous.measurable.comp (measurable_lowerClock_hardDistance 2))).mul
      (measurable_addedMarkSlot A c 2 i j)
  have hzero : ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranch → K z = 0 := by
    filter_upwards [ae_addedMarkSlot_two_eq_zero_off_branch A c hA i j] with z hz hn
    simp only [K, hz hn, mul_zero]
  have h := mark_squared_cartesian_left_of_row c D K hK hzero hR (by
    intro P hP hPD a
    have hmD := (pairMass_le_energy hP).trans hPD
    have hv := vertex_pos c
    let z := c.vertex * invariantMass P
    have hz : z < 1 := calc
      z ≤ c.vertex * D := mul_le_mul_of_nonneg_left hmD hv.le
      _ = D * c.vertex := mul_comm _ _
      _ < 1 := (lt_div_iff₀ hv).1 (by simpa only [one_div] using hD.2)
    have hz₀ : 0 ≤ z := mul_nonneg hv.le (invariantMass_pos_of_future P hP).le
    refine (hrow k P hP hz a i j).trans ?_
    unfold R F
    rw [← mul_assoc]
    gcongr)
  have he : chartNormalization * R * spectralJacBound c 2 =
      C * ENNReal.ofReal ((c.vertex * D)^5 / ((k : ℝ) + 1)^4) := by
    dsimp only [R, C]
    rw [mul_div_assoc, ENNReal.ofReal_mul hV]
    ac_rfl
  simpa only [he] using h

private theorem map_marked_cartesian_left_cyclic (c : Constants) (D : ℝ) (a : Fin 3)
    (w : Shell 2 × Shell 3 → ℝ≥0∞) (hw : Measurable w) :
    let U := {z : Shell 2 × Shell 3 | (total z.1).1 ≤ D}
    let μ := (conservingMeasure 2 3).restrict U
    let l := fun z : Shell 2 × Shell 3 => c.hbar⁻¹ • z.1
    let e := fun z : Shell 2 × Shell 3 => (z.1, z.2 ∘ markedOutputPermutation a)
    (μ.withDensity (w ∘ e)).map l = (μ.withDensity w).map l := by
  intro U μ l e
  have hU : MeasurableSet U := measurableSet_le
    (show Measurable (fun z : Shell 2 × Shell 3 => (total z.1).1) from by
      unfold total nullVec; fun_prop) measurable_const
  have he : MeasurePreserving e (conservingMeasure 2 3) (conservingMeasure 2 3) :=
    conservation_permute_preserving (conservingMeasure_spec 2 3) (Equiv.refl (Fin 2))
      (markedOutputPermutation a)
  have he' : MeasurePreserving e μ μ := by
    refine ⟨he.measurable, ?_⟩
    change ((conservingMeasure 2 3).restrict (e ⁻¹' U)).map e = μ
    rw [← Measure.restrict_map he.measurable hU, he.map_eq]
  have hl : Measurable l := (measurable_const_smul _).comp measurable_fst
  nth_rw 1 [← show l ∘ e = l from rfl]
  rw [← Measure.map_map hl he.measurable,
    (preserve_withDensity he' hw).map_eq]

/-- Every cyclic position of the original mark has the same gated
Cartesian bound as the distinguished last slot. -/
theorem lowerClock_originalMark_cartesian (d : Data) (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ D ∈ Ioo (0 : ℝ) (c.mass / 2), ∀ (k : ℕ) (a : Fin 3) (i j : Axis),
      let U := {z : Shell 2 × Shell 3 | (total z.1).1 ≤ D}
      let K (z : Shell 2 × Shell 3) := d.angular k (originalDistance z.1 z.2 a) *
        originalMark A c z.1 z.2 a i j
      (((conservingMeasure 2 3).restrict U).withDensity
        (fun z => ENNReal.ofReal ((K z)^2) * ‖jac c z.1‖ₑ^2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤
        (C * ENNReal.ofReal ((D / c.mass)^5 / ((k : ℝ) + 1)^4)) • volume := by
  obtain ⟨C, hC, hbound⟩ := lowerClock_originalMark_last_cartesian d A c hA
  refine ⟨C, hC, ?_⟩
  intro D hD k a i j U K
  let K₀ (z : Shell 2 × Shell 3) := d.angular k (originalDistance z.1 z.2 2) *
    originalMark A c z.1 z.2 2 i j
  have hK₀ : Measurable K₀ :=
    ((d.smooth k 0).continuous.measurable.comp (measurable_lowerClock_originalDistance 2)).mul
      (measurable_originalMark A c 2 i j)
  let w (z : Shell 2 × Shell 3) := ENNReal.ofReal (K₀ z ^ 2) * ‖jac c z.1‖ₑ^2
  have hw : Measurable w := (hK₀.pow_const 2).ennreal_ofReal.mul (by unfold jac; fun_prop)
  have he : (fun z : Shell 2 × Shell 3 => ENNReal.ofReal (K z ^ 2) * ‖jac c z.1‖ₑ^2) =
      w ∘ (fun z => (z.1, z.2 ∘ markedOutputPermutation a)) := by
    funext z
    simp only [w, K, K₀, Function.comp_apply, originalDistance_cyclic, originalMark_cyclic_slot]
  rw [he, map_marked_cartesian_left_cyclic c D a w hw]
  exact hbound D hD k i j

/-- The added marked slot has the same bound for every position after
relabeling the outgoing spins in its conserving chart. -/
theorem lowerClock_addedMark_cartesian (d : Data) (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ D ∈ Ioo (0 : ℝ) c.vertex⁻¹,
      ∀ (k : ℕ) (a : Fin 3) (i : Spins 2) (j : Spins 3),
      let U := {z : Shell 2 × Shell 3 | (total z.1).1 ≤ D}
      let K (z : Shell 2 × Shell 3) := (d.angular k (hardDistance z.1 z.2 a) : ℂ) *
        addedMarkSlot A c z.1 z.2 a i j
      (((conservingMeasure 2 3).restrict U).withDensity
        (fun z => ENNReal.ofReal (‖K z‖^2) * ‖jac c z.1‖ₑ^2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤
        (C * ENNReal.ofReal ((c.vertex * D)^5 / ((k : ℝ) + 1)^4)) • volume := by
  obtain ⟨C, hC, hbound⟩ := lowerClock_addedMark_last_cartesian d A c hA
  refine ⟨C, hC, ?_⟩
  intro D hD k a i j U K
  let σ := markedOutputPermutation a
  let K₀ (z : Shell 2 × Shell 3) := (d.angular k (hardDistance z.1 z.2 2) : ℂ) *
    addedMarkSlot A c z.1 z.2 2 i (j ∘ σ)
  have hK₀ : Measurable K₀ := (Complex.continuous_ofReal.measurable.comp
    ((d.smooth k 0).continuous.measurable.comp (measurable_lowerClock_hardDistance 2))).mul
      (measurable_addedMarkSlot A c 2 i (j ∘ σ))
  let w (z : Shell 2 × Shell 3) := ENNReal.ofReal (‖K₀ z‖^2) * ‖jac c z.1‖ₑ^2
  have hw : Measurable w := (hK₀.norm.pow_const 2).ennreal_ofReal.mul (by unfold jac; fun_prop)
  have he : (fun z : Shell 2 × Shell 3 => ENNReal.ofReal (‖K z‖^2) * ‖jac c z.1‖ₑ^2) =
      w ∘ (fun z => (z.1, z.2 ∘ σ)) := by
    funext z
    simp only [w, K, K₀, σ, Function.comp_apply, hardDistance_cyclic,
      addedMarkSlot_output_permute, markedOutputPermutation_two]
  rw [he, map_marked_cartesian_left_cyclic c D a w hw]
  exact hbound D hD k i (j ∘ σ)

end QG.Scalar.Scattering
