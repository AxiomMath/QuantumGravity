import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceMoments
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseFourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.PSeries

/-! Conversion of uniformly controlled higher weighted Fourier L²
modes into the two source prices used by reopening. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private def harmonicLoss (l : ℤ) : ℝ := (1 + (l : ℝ) ^ 2)⁻¹

private def spatialLoss (k : Space3) : ℝ := (1 + ‖k‖ ^ 2)⁻¹

private theorem harmonicLoss_nonneg (l : ℤ) : 0 ≤ harmonicLoss l := by unfold harmonicLoss; positivity

private theorem harmonicLoss_summable : Summable harmonicLoss := by
  let g (l : ℤ) := (if l = 0 then 1 else 0 : ℝ) + |(l : ℝ)| ^ (-2 : ℝ)
  have hg₁ : Summable (fun l : ℤ => if l = 0 then (1 : ℝ) else 0) := by
    apply summable_of_hasFiniteSupport
    refine (Set.finite_singleton (0 : ℤ)).subset fun l hl => ?_
    by_contra hn
    have hne : l ≠ 0 := fun h => hn (h ▸ Set.mem_singleton _)
    exact hl (ite_eq_right hne)
  have hg₂ := Real.summable_abs_int_rpow (b := 2) (by norm_num)
  refine (hg₁.add hg₂).of_nonneg_of_le harmonicLoss_nonneg ?_
  intro l
  change harmonicLoss l ≤ g l
  by_cases h : l = 0
  · subst l
    norm_num [harmonicLoss, g, Real.zero_rpow]
  · simp only [g, ite_eq_right h, zero_add, harmonicLoss]
    rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]
    exact inv_le_inv₀ (by positivity) (by positivity) |>.mpr (by linarith)

private theorem harmonicLoss_mass_finite : (∑' l : ℤ, ENNReal.ofReal (harmonicLoss l)) < ∞ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg harmonicLoss_nonneg harmonicLoss_summable]
  exact ENNReal.ofReal_lt_top

private theorem spatialLoss_nonneg (k : Space3) : 0 ≤ spatialLoss k := by unfold spatialLoss; positivity

private theorem spatialLoss_le_one (k : Space3) : spatialLoss k ≤ 1 := by
  unfold spatialLoss
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖k‖])

private theorem spatialLoss_memLp : MemLp spatialLoss 2 (volume : Measure Space3) := by
  have hm : Continuous spatialLoss := by
    unfold spatialLoss
    apply (continuous_const.add (continuous_norm.pow 2)).inv₀
    intro k
    change (1 : ℝ) + ‖k‖ ^ 2 ≠ 0
    positivity
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) ENNReal.ofNat_ne_top).mp ?_
  have hi : Integrable (fun k : Space3 => ((1 : ℝ) + ‖k‖ ^ 2) ^ (-4 / 2 : ℝ)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [Space3])
  convert hi using 1
  funext k
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (spatialLoss_nonneg k)]
  unfold spatialLoss
  rw [show (-4 / 2 : ℝ) = -2 by norm_num, Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]

private theorem weightedMode_loseTwo (s : ℕ) (f : ModeDensity) (l : ℤ) :
    weightedMode s f l = harmonicLoss l • (spatialLoss • weightedMode (s + 2) f l) := by
  funext k
  let h := Real.sqrt (1 + (l : ℝ) ^ 2)
  have hh : h ^ 2 = 1 + (l : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have hk : ScalarModel.bracket k ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hp : (h ^ 2) * ScalarModel.bracket k ^ 2 ≠ 0 := by
    rw [hh, hk]
    positivity
  simp only [weightedMode, auxModeWeight, Pi.smul_apply, Complex.real_smul]
  change (((h * ScalarModel.bracket k) ^ s : ℝ) : ℂ) * f l k =
    (harmonicLoss l : ℂ) * ((spatialLoss k : ℂ) * ((((h * ScalarModel.bracket k) ^ (s + 2) : ℝ) : ℂ) * f l k))
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  push_cast
  norm_cast
  rw [pow_add, mul_pow]
  change _ = (1 + (l : ℝ) ^ 2)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹ * _
  rw [← hh, ← hk]
  calc
    _ = (h ^ 2 * ScalarModel.bracket k ^ 2)⁻¹ * (h ^ 2 * ScalarModel.bracket k ^ 2) * (h * ScalarModel.bracket k) ^ s := by
      rw [inv_mul_cancel₀ hp, one_mul, mul_pow]
    _ = _ := by simp only [mul_inv, mul_pow]; ring

/-- An upper bound for each mode in the common higher weight supplies both
source norms at the lower weight, with constants independent of Q. -/
theorem developedSource_price_of_weightedL2 (s : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) {B : ℝ≥0∞}
    (hB : ∀ l, eLpNorm (weightedMode (s + 2) f l) 2 volume ≤ B) :
    modeSourceNorm s 1 f ≤ (∑' l : ℤ, ENNReal.ofReal (harmonicLoss l)) * eLpNorm spatialLoss 2 volume * B ∧
      modeSourceNorm s 2 f ≤ (∑' l : ℤ, ENNReal.ofReal (harmonicLoss l)) * B := by
  let _ : ENNReal.HolderTriple 2 2 1 := by
    have h : Real.HolderTriple 2 2 1 := by rw [Real.holderTriple_iff]; norm_num
    simpa using h.ennrealOfReal
  have hcost (l : ℤ) :
      eLpNorm (spatialLoss • weightedMode (s + 2) f l) 1 volume ≤ eLpNorm spatialLoss 2 volume * B :=
    (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) spatialLoss_memLp.aestronglyMeasurable (weightedMode_measurable (hf l).aestronglyMeasurable)).trans
      (mul_le_mul_right (hB l) _)
  constructor
  · unfold modeSourceNorm
    rw [mul_assoc, ← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro l
    rw [weightedMode_loseTwo, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (harmonicLoss_nonneg l)]
    exact mul_le_mul_right (hcost l) _
  · unfold modeSourceNorm
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro l
    rw [weightedMode_loseTwo, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (harmonicLoss_nonneg l)]
    apply mul_le_mul_right _ _
    refine (eLpNorm_mono (spatialLoss_memLp.aestronglyMeasurable.smul (weightedMode_measurable (hf l).aestronglyMeasurable))
      (fun k => ?_)).trans (hB l)
    change ‖spatialLoss k • weightedMode (s + 2) f l k‖ ≤ ‖weightedMode (s + 2) f l k‖
    rw [norm_smul, Real.norm_of_nonneg (spatialLoss_nonneg k)]
    exact mul_le_of_le_one_left (norm_nonneg _) (spatialLoss_le_one k)

theorem developedSource_prices_finite_of_weightedL2 (s : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) {B : ℝ≥0∞} (hBf : B < ∞)
    (hB : ∀ l, eLpNorm (weightedMode (s + 2) f l) 2 volume ≤ B) :
    modeSourceNorm s 1 f < ∞ ∧ modeSourceNorm s 2 f < ∞ := by
  have h := developedSource_price_of_weightedL2 s hf hB
  exact ⟨h.1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top harmonicLoss_mass_finite spatialLoss_memLp.eLpNorm_lt_top) hBf),
    h.2.trans_lt (ENNReal.mul_lt_top harmonicLoss_mass_finite hBf)⟩

/-- The ordinary cylindrical Sobolev weight at order twice `s`. -/
def cylinderWeightedMode (s : ℕ) (f : ModeDensity) (p : PhaseFrequency) : ℂ :=
  ((1 + (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2) ^ s : ℝ) * f p.1 p.2

private theorem cylinderWeightedMode_measurable (m : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) : Measurable (cylinderWeightedMode m f) := by
  apply measurable_from_prod_countable_right
  intro l
  have hc : Continuous (fun k : Space3 => (((1 + (l : ℝ) ^ 2 + ‖k‖ ^ 2) ^ m : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).pow _)
  exact hc.measurable.mul (hf l)

private theorem cylinderWeight_le_auxModeWeight (m : ℕ) (l : ℤ) (k : Space3) :
    (1 + (l : ℝ) ^ 2 + ‖k‖ ^ 2) ^ m ≤ auxModeWeight (2 * m) l k := by
  unfold auxModeWeight
  rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity),
    show ScalarModel.bracket k ^ 2 = 1 + ‖k‖ ^ 2 from QG.Geometry.bracket_sq k]
  apply pow_le_pow_left₀ (by positivity) _ m
  nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (sq_nonneg ‖k‖)]

/-- The initial weighted L² graph rates also give the ordinary cylindrical
Sobolev norm, by the Fourier characterization of that norm. -/
theorem cylinderL2_le_modeSourceNorm_two (m : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderWeightedMode m f) 2 phaseFrequencyMeasure ≤ modeSourceNorm (2 * m) 2 f := by
  let g := cylinderWeightedMode m f
  let B := modeSourceNorm (2 * m) 2 f
  let u := weightedMode (2 * m) f
  have hm : Measurable g := cylinderWeightedMode_measurable m hf
  have hmu (l : ℤ) : AEStronglyMeasurable (u l) volume :=
    weightedMode_measurable (hf l).aestronglyMeasurable
  have hle (l : ℤ) (k : Space3) : ‖g (l,k)‖ ≤ ‖u l k‖ := by
    rw [show u l k = weightedMode (2 * m) f l k from rfl, norm_weightedMode]
    have hpos : 0 ≤ (1 + (l : ℝ) ^ 2 + ‖k‖ ^ 2) ^ m := by positivity
    simp only [g, cylinderWeightedMode, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (cylinderWeight_le_auxModeWeight m l k) (norm_nonneg _)
  have hsq (l : ℤ) :
      (∫⁻ k, ‖u l k‖ₑ ^ (2 : ℕ) ∂volume) = eLpNorm (u l) 2 volume ^ (2 : ℕ) := by
    have hh := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) (hmu l)
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using hh.symm
  have hgsq : eLpNorm g 2 phaseFrequencyMeasure ^ (2 : ℕ) =
      ∫⁻ p, ‖g p‖ₑ ^ (2 : ℕ) ∂phaseFrequencyMeasure := by
    have hh := eLpNorm_nnreal_pow_eq_lintegral (μ := phaseFrequencyMeasure)
      (p := (2 : ℝ≥0)) (by norm_num) hm.aestronglyMeasurable
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using hh
  change eLpNorm g 2 phaseFrequencyMeasure ≤ B
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, hgsq, phaseFrequencyMeasure,
    lintegral_prod _ (hm.enorm.pow_const 2).aemeasurable, lintegral_count]
  have hi (l : ℤ) : eLpNorm (u l) 2 volume ≤ B := by
    change eLpNorm (u l) 2 volume ≤ ∑' j : ℤ, eLpNorm (u j) 2 volume
    exact ENNReal.le_tsum (f := fun j => eLpNorm (u j) 2 volume) l
  calc
    _ ≤ ∑' l, eLpNorm (u l) 2 volume ^ (2 : ℕ) := by
      apply ENNReal.tsum_le_tsum
      intro l
      rw [← hsq]
      exact lintegral_mono fun k => pow_le_pow_left' (enorm_le_iff_norm_le.mpr (hle l k)) 2
    _ ≤ ∑' l, B * eLpNorm (u l) 2 volume := by
      apply ENNReal.tsum_le_tsum
      intro l
      exact pow_two (eLpNorm (u l) 2 volume) ▸ mul_le_mul' (hi l) le_rfl
    _ = B ^ (2 : ℕ) := by
      rw [ENNReal.tsum_mul_left, pow_two]
      rfl

/-- A finite weighted harmonic price gives ordinary cylindrical Sobolev
membership with respect to counting times Lebesgue measure. -/
theorem cylinderL2_of_modeSourceNorm_two (m : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h : modeSourceNorm (2 * m) 2 f < ∞) :
    MemLp (cylinderWeightedMode m f) 2 phaseFrequencyMeasure :=
  (cylinderL2_le_modeSourceNorm_two m hf).trans_lt h

private theorem auxModeWeight_le_cylinder (s : ℕ) (l : ℤ) (k : Space3) :
    auxModeWeight s l k ≤ (1 + (l : ℝ) ^ 2 + ‖k‖ ^ 2) ^ s := by
  let A := 1 + (l : ℝ) ^ 2 + ‖k‖ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hl : Real.sqrt (1 + (l : ℝ) ^ 2) ≤ Real.sqrt A :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hk : ScalarModel.bracket k ≤ Real.sqrt A :=
    Real.sqrt_le_sqrt (by dsimp [A]; linarith [sq_nonneg (l : ℝ)])
  unfold auxModeWeight
  apply pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (QG.Geometry.bracket_pos k).le) _ s
  exact (mul_le_mul hl hk (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hA)

private theorem weightedMode_section_le_cylinderL2 (s : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    ∀ l, eLpNorm (weightedMode (s + 2) f l) 2 volume ≤
      eLpNorm (cylinderWeightedMode (s + 2) f) 2 phaseFrequencyMeasure := by
  intro l
  let g := cylinderWeightedMode (s + 2) f
  have hm : Measurable g := cylinderWeightedMode_measurable _ hf
  have hd : (Measure.dirac l).prod (volume : Measure Space3) ≤ phaseFrequencyMeasure :=
    Measure.prod_mono (Measure.le_sum Measure.dirac l) le_rfl
  calc
    eLpNorm (weightedMode (s + 2) f l) 2 volume ≤ eLpNorm (fun k => g (l,k)) 2 volume := by
      apply eLpNorm_mono (weightedMode_measurable (hf l).aestronglyMeasurable)
      intro k
      rw [norm_weightedMode]
      simp only [g, cylinderWeightedMode, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (l : ℝ) ^ 2 + ‖k‖ ^ 2) ^ (s + 2))]
      exact mul_le_mul_of_nonneg_right (auxModeWeight_le_cylinder (s + 2) l k) (norm_nonneg _)
    _ = eLpNorm g 2 ((Measure.dirac l).prod volume) := by
      rw [Measure.dirac_prod]
      have hmk : Measurable (Prod.mk l : Space3 → PhaseFrequency) := measurable_const.prodMk measurable_id
      exact (eLpNorm_map_measure hm.aestronglyMeasurable hmk.aemeasurable).symm
    _ ≤ _ := eLpNorm_mono_measure g hd

/-- The order-`2(s+2)` cylindrical norm pays the order-`s` source norms
with constants independent of the carrier and the profile. -/
theorem developedSource_price_of_cylinderL2 (s : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    let B := eLpNorm (cylinderWeightedMode (s + 2) f) 2 phaseFrequencyMeasure
    modeSourceNorm s 1 f ≤
      (∑' l : ℤ, ENNReal.ofReal (harmonicLoss l)) * eLpNorm spatialLoss 2 volume * B ∧
    modeSourceNorm s 2 f ≤ (∑' l : ℤ, ENNReal.ofReal (harmonicLoss l)) * B :=
  developedSource_price_of_weightedL2 s hf (weightedMode_section_le_cylinderL2 s hf)

/-- A single finite loss constant applies at every order and to both
source norms. -/
theorem exists_developedSource_cylinderL2_constant :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (s : ℕ) {f : ModeDensity}, (∀ l, Measurable (f l)) →
      let B := eLpNorm (cylinderWeightedMode (s + 2) f) 2 phaseFrequencyMeasure
      max (modeSourceNorm s 1 f) (modeSourceNorm s 2 f) ≤ K * B := by
  let L : ℝ≥0∞ := ∑' l : ℤ, ENNReal.ofReal (harmonicLoss l)
  let M : ℝ≥0∞ := eLpNorm spatialLoss 2 volume
  refine ⟨max (L * M) L, max_lt (ENNReal.mul_lt_top harmonicLoss_mass_finite
    spatialLoss_memLp.eLpNorm_lt_top) harmonicLoss_mass_finite, ?_⟩
  intro s f hf
  have hb := developedSource_price_of_cylinderL2 s hf
  exact max_le (hb.1.trans (mul_le_mul' (le_max_left (L * M) L) le_rfl))
    (hb.2.trans (mul_le_mul' (le_max_right (L * M) L) le_rfl))

theorem developedSource_prices_finite_of_cylinderL2 (s : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l))
    (h : MemLp (cylinderWeightedMode (s + 2) f) 2 phaseFrequencyMeasure) :
    modeSourceNorm s 1 f < ∞ ∧ modeSourceNorm s 2 f < ∞ :=
  developedSource_prices_finite_of_weightedL2 s hf h.eLpNorm_lt_top
    (weightedMode_section_le_cylinderL2 s hf)

/-- All fixed-order cylindrical Sobolev estimates supply the moments
needed for the physical-translation reopening theorem. -/
theorem developedSource_moments_finite_of_all_cylinderL2 (s : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l))
    (h : ∀ m, MemLp (cylinderWeightedMode m f) 2 phaseFrequencyMeasure) (n : ℕ) :
    sourceMoment s 1 envelopeFrequency f n < ∞ ∧ sourceMoment s 2 envelopeFrequency f n < ∞ := by
  have hp (k : ℕ) := developedSource_prices_finite_of_cylinderL2 (s + k) hf (h (s + k + 2))
  exact ⟨sourceMoment_envelope_lt_top_of_all_weights s 1 hf (fun k => (hp k).1) n,
    sourceMoment_envelope_lt_top_of_all_weights s 2 hf (fun k => (hp k).2) n⟩

/-- The initial value is priced in weighted L¹, including its possible
Newton tail. Only the developed increment uses cylindrical L². -/
theorem developedValue_moment_finite_of_increment (s : ℕ) {a w : ModeDensity}
    (ha : ∀ l, Measurable (a l)) (hw : ∀ l, Measurable (w l))
    (hA : ∀ m, modeSourceNorm m 1 a < ∞)
    (hW : ∀ m, MemLp (cylinderWeightedMode m w) 2 phaseFrequencyMeasure) (n : ℕ) :
    sourceMoment s 1 envelopeFrequency (a + w) n < ∞ := by
  apply sourceMoment_envelope_lt_top_of_all_weights s 1 (fun l => (ha l).add (hw l)) _ n
  intro k
  exact (modeSourceNorm_add_le (s + k) le_rfl a w).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hA _, (developedSource_prices_finite_of_cylinderL2 _ hw (hW _)).1⟩)

end QG.Scalar.Geometry.AuxiliaryPrice
