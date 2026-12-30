import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkExactRow
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkExactRow
import QG.Scalar.Scattering.Collision.Occupation.MarkedBandMass
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkCartesian
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkEnergyMarginal

/-! Keep the mass power of each marked row when passing to Cartesian marginals. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private toCartesianShell spectralJacBound spectralJacBound_ne_top jac_indicator_integral_le
  preserve_withDensity from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkEnergyMarginal

def markedLabCut (D : ℝ) : Set (Shell 2 × Shell 3) := {z | (total z.1).1 ≤ D}

theorem measurableSet_markedLabCut (D : ℝ) : MeasurableSet (markedLabCut D) := by
  have ht : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  exact measurableSet_le (ht.measurable.comp measurable_fst).fst measurable_const

private theorem markedLeg_nonneg (k : Space3) : 0 ≤ legMeasure k := by
  unfold legMeasure
  positivity

private theorem markedRow_left_at {D : ℝ} {W : Shell 2 × Shell 3 → ℝ≥0∞}
    (hW : Measurable W)
    (hoff : ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranch → W z = 0)
    {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (hrow : ∀ P ∈ futureCone, P.1 ≤ D → ∀ u : Angle,
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k) * W (boostedRestPair P u, markedTripleAtTotal P k n)
        ∂phaseTwo) ≤ R)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) (hfin : ∀ p, F p ≠ ⊤)
    (hcut : ∀ p, D < (total p).1 → F p = 0) :
    (∫⁻ z, W z * F z.1 ∂conservingMeasure 2 3) ≤
      (ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * R) * ∫⁻ p, F p ∂pairSpectral := by
  let g (z : Shell 2 × Shell 3) := W z * F z.1
  have hg : Measurable g := hW.mul (hF.comp measurable_fst)
  have hrestrict : (∫⁻ z, g z ∂conservingMeasure 2 3) =
      ∫⁻ z in pairTripleBranch, g z ∂conservingMeasure 2 3 := by
    rw [← lintegral_indicator isOpen_pairTripleBranch.measurableSet]
    apply lintegral_congr_ae
    filter_upwards [hoff] with z hz
    by_cases hs : z ∈ pairTripleBranch
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs]
      simp [g, hz hs]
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
    (W (boostedRestPair P u, markedTripleAtTotal P k n) * f) ∂phaseTwo) ≤ R * f
  by_cases hPD : P.1 ≤ D
  · have he (k : Space3) (n : Angle) : ENNReal.ofReal (legMeasure k) *
        (W (boostedRestPair P u, markedTripleAtTotal P k n) * f) =
          f * (ENNReal.ofReal (legMeasure k) * W (boostedRestPair P u, markedTripleAtTotal P k n)) := by
      ac_rfl
    simp_rw [he, lintegral_const_mul' f _ hf]
    rw [mul_comm R]
    exact mul_le_mul_of_nonneg_left (hrow P hP hPD u) (by positivity)
  · have hz : f = 0 := hcut _ (by simpa only [total_boostedRestPair P hP u] using lt_of_not_ge hPD)
    simp [hz]

private theorem markedCartesian_left_at (c : Constants) {D : ℝ}
    {W : Shell 2 × Shell 3 → ℝ≥0∞} (hW : Measurable W)
    (hoff : ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranch → W z = 0)
    {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (hrow : ∀ P ∈ futureCone, P.1 ≤ D → ∀ u : Angle,
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k) * W (boostedRestPair P u, markedTripleAtTotal P k n)
        ∂phaseTwo) ≤ R) :
    (((conservingMeasure 2 3).restrict (markedLabCut D)).withDensity
      (fun z => W z * ‖jac c z.1‖ₑ^2)).map (fun z => c.hbar⁻¹ • z.1) ≤
      (ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * R * spectralJacBound c 2) • volume := by
  let l : Shell 2 × Shell 3 → Shell 2 := toCartesianShell c ∘ Prod.fst
  have hl : Measurable l := (measurable_const_smul _).comp measurable_fst
  change (((conservingMeasure 2 3).restrict (markedLabCut D)).withDensity _).map l ≤ _
  refine Measure.le_iff.mpr fun S hS => ?_
  let T := toCartesianShell c ⁻¹' S
  let Z : Set (Shell 2) := {p | (total p).1 ≤ D}
  have hT : MeasurableSet T := (measurable_const_smul _) hS
  have hZ : MeasurableSet Z := by
    have ht : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
    exact measurableSet_le ht.measurable.fst measurable_const
  let F := (T ∩ Z).indicator (fun p => ‖jac c p‖ₑ^2)
  have hF : Measurable F := by
    exact (by unfold jac; fun_prop : Measurable (fun p : Shell 2 => ‖jac c p‖ₑ^2)).indicator
      (hT.inter hZ)
  have hfin (p : Shell 2) : F p ≠ ⊤ := by
    by_cases hp : p ∈ T ∩ Z
    · rw [show F p = _ from indicator_of_mem hp _]; finiteness
    · simp [F, hp]
  have hcut (p) (hp : D < (total p).1) : F p = 0 :=
    indicator_of_notMem (fun h => (not_le_of_gt hp) h.2) _
  rw [Measure.map_apply hl hS, withDensity_apply _ (hl hS), Measure.restrict_restrict (hl hS),
    Measure.smul_apply, smul_eq_mul]
  have hpre : l ⁻¹' S ∩ markedLabCut D = Prod.fst ⁻¹' (T ∩ Z) := rfl
  rw [hpre, ← lintegral_indicator (measurable_fst (hT.inter hZ)), mul_assoc]
  have he (z : Shell 2 × Shell 3) :
      (Prod.fst ⁻¹' (T ∩ Z)).indicator (fun z => W z * ‖jac c z.1‖ₑ^2) z = W z * F z.1 := by
    by_cases hz : z.1 ∈ T ∩ Z
    · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' (T ∩ Z) from hz)]
      rw [show F z.1 = _ from indicator_of_mem hz _]
    · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' (T ∩ Z) from hz)]
      rw [show F z.1 = 0 from indicator_of_notMem hz _, mul_zero]
  simp_rw [he]
  refine (markedRow_left_at hW hoff hR hrow hF hfin hcut).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (lintegral_mono fun p => ?_) (jac_indicator_integral_le (U := pairTimelike) c S hS)
  exact indicator_le_indicator_of_subset inter_subset_left (fun _ => by positivity) p

private theorem markedCartesian_left_permute (c : Constants) (D : ℝ) (a : Fin 3)
    {W : Shell 2 × Shell 3 → ℝ≥0∞} (hW : Measurable W) {C : ℝ≥0∞}
    (hL : (((conservingMeasure 2 3).restrict (markedLabCut D)).withDensity
      (fun z => W z * ‖jac c z.1‖ₑ^2)).map (fun z => c.hbar⁻¹ • z.1) ≤ C • volume) :
    (((conservingMeasure 2 3).restrict (markedLabCut D)).withDensity
      (fun z => W (z.1, z.2 ∘ markedOutputPermutation a) * ‖jac c z.1‖ₑ^2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤ C • volume := by
  let μ := (conservingMeasure 2 3).restrict (markedLabCut D)
  let e (z : Shell 2 × Shell 3) := (z.1, z.2 ∘ markedOutputPermutation a)
  let l (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.1
  have he₀ : MeasurePreserving e (conservingMeasure 2 3) (conservingMeasure 2 3) :=
    conservation_permute_preserving (conservingMeasure_spec 2 3) (Equiv.refl (Fin 2))
      (markedOutputPermutation a)
  have he : MeasurePreserving e μ μ := he₀.restrict_preimage (measurableSet_markedLabCut D)
  have hl : Measurable l := (measurable_const_smul _).comp measurable_fst
  let w (z : Shell 2 × Shell 3) := W z * ‖jac c z.1‖ₑ^2
  have hw : Measurable w := hW.mul (by unfold jac; fun_prop)
  change (μ.withDensity (w ∘ e)).map l ≤ _
  rw [← show l ∘ e = l from rfl, ← Measure.map_map hl he.measurable,
    (preserve_withDensity he hw).map_eq]
  exact hL

private def markedLeftConstant (c : Constants) (J : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * ENNReal.ofReal J * phaseTwo univ * solid univ * spectralJacBound c 2

private theorem markedLeftConstant_ne_top (c : Constants) (J : ℝ) : markedLeftConstant c J ≠ ⊤ := by
  have : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h := spectralJacBound_ne_top c 2
  unfold markedLeftConstant solid
  finiteness

theorem exists_originalMark_exact_left_band (A : CollisionData) (c : Constants) (hA : A.ratio = ratio) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ b : ℕ, ∀ D ∈ Ioc (0 : ℝ) δ,
      ∀ a : Fin 3, ∀ i j : Axis,
        (((conservingMeasure 2 3).restrict (markedLabCut D)).withDensity
          (fun z => ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1
            (z.2 ∘ markedOutputPermutation a) i j)^2) * ‖jac c z.1‖ₑ^2)).map
          (fun z => c.hbar⁻¹ • z.1) ≤
          (C * ENNReal.ofReal (D^2*(1+|Real.log D|)^(2*b))) • volume := by
  obtain ⟨K, hK, hrow⟩ := exists_energyNormalized_originalMark_exact_square_row_bound A c hA
  obtain ⟨J, hJ, hj⟩ := exists_markedMassLog_lab_bound c.mass⁻¹ (inv_pos.mpr (planck_pos c)) 3
  refine ⟨1/c.mass⁻¹, by positivity [planck_pos c], markedLeftConstant c (K*J),
    markedLeftConstant_ne_top _ _, 3, ?_⟩
  intro D hD a i j
  let W (z : Shell 2 × Shell 3) := ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1 z.2 i j)^2)
  have hW : Measurable W := ((measurable_energyNormalizedOriginalMark A c i j).pow_const 2).ennreal_ofReal
  let U := D^2*(1+|Real.log D|)^(2*3 : ℕ)
  let R := ENNReal.ofReal (K*J*U) * phaseTwo univ * solid univ
  have : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hR : R ≠ ⊤ := by unfold R solid; finiteness
  apply markedCartesian_left_permute c D a hW
  have h := markedCartesian_left_at c (D := D) hW
    (by
      filter_upwards [ae_originalMark_eq_zero_off_pairTripleBranch A c i j] with z hz hs
      simp [W, energyNormalizedOriginalMark, hz hs]) hR
    (fun P hP hPD u => by
      have hm := hj D hD P hP hPD
      rw [inv_mul_eq_div] at hm
      simp only [W, ← ENNReal.ofReal_mul (markedLeg_nonneg _)]
      refine (hrow P hP u i j).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc K, mul_assoc K]
      exact mul_le_mul_of_nonneg_left hm hK)
  have he : ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * R * spectralJacBound c 2 =
      markedLeftConstant c (K*J) * ENNReal.ofReal U := by
    unfold R markedLeftConstant
    rw [ENNReal.ofReal_mul (mul_nonneg hK hJ)]
    ac_rfl
  rwa [he] at h

theorem exists_addedMark_exact_left_band (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ b : ℕ, ∀ D ∈ Ioc (0 : ℝ) δ,
      ∀ a : Fin 3, ∀ i : Spins 2, ∀ j : Spins 3,
        (((conservingMeasure 2 3).restrict (markedLabCut D)).withDensity
          (fun z => ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 a i j‖^2) * ‖jac c z.1‖ₑ^2)).map
          (fun z => c.hbar⁻¹ • z.1) ≤
          (C * ENNReal.ofReal (D^2*(1+|Real.log D|)^(2*b))) • volume := by
  obtain ⟨K, hK, b, hrow⟩ := exists_energyNormalizedAddedMark_exact_square_row_bound c
  obtain ⟨J, hJ, hj⟩ := exists_markedMassLog_lab_bound c.vertex (vertex_pos c) b
  refine ⟨1/c.vertex, by positivity [vertex_pos c], markedLeftConstant c (K*J),
    markedLeftConstant_ne_top _ _, b, ?_⟩
  intro D hD a i j
  let j' := j ∘ markedOutputPermutation a
  let W (z : Shell 2 × Shell 3) := ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 2 i j'‖^2)
  have hW : Measurable W := ((measurable_energyNormalizedAddedMark A c 2 i j').norm.pow_const 2).ennreal_ofReal
  let U := D^2*(1+|Real.log D|)^(2*b)
  let R := ENNReal.ofReal (K*J*U) * phaseTwo univ * solid univ
  have : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hR : R ≠ ⊤ := by unfold R solid; finiteness
  simp_rw [← energyNormalizedAddedMark_output_permute A c _ _ a i j]
  apply markedCartesian_left_permute c D a hW
  have h := markedCartesian_left_at c (D := D) hW
    (by
      filter_upwards [ae_addedMarkSlot_two_eq_zero_off_branch A c hA i j'] with z hz hs
      simp [W, energyNormalizedAddedMark, hz hs]) hR
    (fun P hP hPD u => by
      simp only [W, ← ENNReal.ofReal_mul (markedLeg_nonneg _)]
      refine (hrow A hA P hP u i j').trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc K, mul_assoc K]
      exact mul_le_mul_of_nonneg_left (hj D hD P hP hPD) hK)
  have he : ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * R * spectralJacBound c 2 =
      markedLeftConstant c (K*J) * ENNReal.ofReal U := by
    unfold R markedLeftConstant
    rw [ENNReal.ofReal_mul (mul_nonneg hK hJ)]
    ac_rfl
  rwa [he] at h


end QG.Scalar.Scattering
