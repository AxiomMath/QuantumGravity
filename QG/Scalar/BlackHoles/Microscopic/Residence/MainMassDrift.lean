import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLowDebit
import QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh
import QG.Scalar.BlackHoles.Evaporation.Observations.FactorialMoments
import Mathlib.Analysis.Calculus.MeanValue

/-! The main-list mass increment of one stationary contact. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Scalar.Records
open scoped Classical BigOperators ENNReal NNReal

namespace QG.Scalar.Microscopic.MainMassDrift

open private tsum_occupation_product tsum_ofReal_geometric_mul
  from QG.Scalar.BlackHoles.Microscopic.Residence.CavityDiscard
open private cavityFrequency cavityTransmission cavityFrequency_pos cavityTransmission_bounds
  thermalParameter thermalParameter_bounds conditional_eq_geometric wordOnEquiv wordOn_apply wordOn
  countableModeIndex from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private transition_eq_zero_of_index_gt from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLowDebit
open private conditional_integrable emitted_hasSum_one dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceComparison

private theorem geometricWeight_nonneg {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    0 ≤ geometricOccupationWeight q n :=
  mul_nonneg (sub_nonneg.mpr hq.2.le) (pow_nonneg hq.1 n)

private theorem geometricWeight_tsum_one {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) :
    (∑' n, ENNReal.ofReal (geometricOccupationWeight q n)) = 1 := by
  simp only [geometricOccupationWeight]
  rw [tsum_ofReal_geometric_mul (sub_nonneg.mpr hq.2.le) hq.1 hq.2,
    div_self (sub_pos.mpr hq.2).ne', ENNReal.ofReal_one]

private theorem geometricWeight_first {q k : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hk : 0 ≤ k) :
    (∑' n : ℕ, ENNReal.ofReal (k * n) * ENNReal.ofReal (geometricOccupationWeight q n)) =
      ENNReal.ofReal (k * (q / (1 - q))) := by
  have hs : HasSum (fun n : ℕ => k * ((n : ℝ) * geometricOccupationWeight q n))
      (k * (q / (1 - q))) := by
    simpa using (QG.Scalar.Evaporation.geometricOccupation_factorial_moment hq.1 hq.2 1).mul_left k
  simp_rw [← ENNReal.ofReal_mul (mul_nonneg hk (Nat.cast_nonneg _)), mul_assoc]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg hk (mul_nonneg (Nat.cast_nonneg n) (geometricWeight_nonneg hq n)))
    hs.summable, hs.tsum_eq]

private theorem geometricProduct_first {ι : Type*} [Fintype ι] (k q : ι → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) :
    (∑' a : ι → ℕ, ENNReal.ofReal (occupationEnergy k a) *
        ∏ i, ENNReal.ofReal (geometricOccupationWeight (q i) (a i))) =
      ENNReal.ofReal (∑ i, k i * (q i / (1 - q i))) := by
  let p (i : ι) (n : ℕ) := ENNReal.ofReal (geometricOccupationWeight (q i) n)
  change (∑' a : ι → ℕ, ENNReal.ofReal (occupationEnergy k a) * ∏ i, p i (a i)) = _
  have hsum (a : ι → ℕ) :
      ENNReal.ofReal (occupationEnergy k a) = ∑ i, ENNReal.ofReal (k i * a i) :=
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hk i) (Nat.cast_nonneg _))
  simp_rw [hsum, Finset.sum_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (hk i) (div_nonneg (hq i).1 (sub_nonneg.mpr (hq i).2.le)))]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro i _
  let f (j : ι) (n : ℕ) := if j = i then ENNReal.ofReal (k j * n) * p j n else p j n
  have hprod (a : ι → ℕ) : ENNReal.ofReal (k i * a i) * ∏ j, p j (a j) = ∏ j, f j (a j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => f j (a j)) (Finset.mem_univ i), ← mul_assoc]
    congr 1
    · simp [f]
    · exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  simp_rw [hprod, tsum_occupation_product f]
  rw [← Finset.mul_prod_erase _ (fun j => ∑' n, f j n) (Finset.mem_univ i)]
  have hone : (∏ j ∈ Finset.univ.erase i, ∑' n, f j n) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simpa only [f, ite_eq_right (Finset.ne_of_mem_erase hj), p] using geometricWeight_tsum_one (hq j)
  rw [hone, mul_one]
  simpa only [f, ite_eq_left rfl, p] using geometricWeight_first (hq i) (hk i)

private theorem expRatio {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) = 1 / (Real.exp x - 1) := by
  have he : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
  have hd : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  rw [Real.exp_neg]
  field_simp

/-- First energy moment of the whole unthinned thermal product, including vacuum. -/
theorem thermalOccupationProduct_firstMoment {ι : Type*} [Fintype ι]
    (ω : ι → ℝ) (hω : ∀ i, 0 < ω i) {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M) :
    (∑' a : ι → ℕ, ENNReal.ofReal (M * occupationEnergy ω a) * thermalOccupationProduct ω u a) =
      ENNReal.ofReal (∑ i, M * ω i / (Real.exp (u * ω i) - 1)) := by
  have hscale (a : ι → ℕ) : M * occupationEnergy ω a = occupationEnergy (fun i => M * ω i) a := by
    simp only [occupationEnergy, Finset.mul_sum, mul_assoc]
  simp_rw [hscale, thermalOccupationProduct]
  rw [geometricProduct_first _ _ (fun i => mul_nonneg hM (hω i).le)
    (fun i => ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) (hω i))⟩)]
  have hratio (i : ι) := expRatio (mul_pos hu (hω i))
  simp_rw [neg_mul, hratio, mul_one_div]

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- Positive scaled mass debit of a word. The signed mass increment is its negative. -/
def scaledDebit (s : IdleLaw.Setting) (M : ℝ) (α : IdleLaw.Word) : ℝ :=
  M * IdleLaw.mass s (index α)

/-- Full thinned reference mean at a positive inverse temperature. -/
def productMean (g : Gates F d) (m : ℕ) (M u : ℝ) : ℝ :=
  ∑ i : g.slots.I m, M * cavityFrequency g.slots m i *
    (cavityTransmission g.slots F m i / (Real.exp (u * cavityFrequency g.slots m i) - 1))

private theorem thermalParameter_ratio {ω T u : ℝ} (hw : 0 < ω) (hT : 0 ≤ T) (hu : 0 < u) :
    thermalParameter ω T u / (1 - thermalParameter ω T u) = T / (Real.exp (u * ω) - 1) := by
  let n := T / (Real.exp (u * ω) - 1)
  have hn : 0 ≤ n := div_nonneg hT (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hu hw))).le
  change (n / (1 + n)) / (1 - n / (1 + n)) = n
  have he : 1 - n / (1 + n) = (1 + n)⁻¹ := by
    field_simp
    ring
  rw [he, div_inv_eq_mul, div_mul_cancel₀ _ (by positivity : 1 + n ≠ 0)]

private theorem wordEnergy_eq {I : Finset Bin} (α : IdleLaw.Word) (hα : part α I) :
    occupationEnergy (fun i : I => IdleLaw.mass s i.val.2) (fun i => α i.val) =
      IdleLaw.mass s (index α) := by
  rw [stationaryOccupation_energy_eq_mass]
  congr 1
  rw [Finset.sum_coe_sort I (fun i : Bin => i.2 * α i)]
  unfold index Finsupp.sum
  exact (Finset.sum_subset hα (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])).symm

/-- Exact first moment of the canonical thinned word law at positive temperature. -/
theorem conditional_firstMoment (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {M u : ℝ} (hM : 0 ≤ M) (hu : 0 < u) :
    (∑' α, ENNReal.ofReal (scaledDebit s M α) * ENNReal.ofReal (conditional g m u α)) =
      ENNReal.ofReal (productMean g m M u) := by
  let I := g.slots.I m
  let ω := cavityFrequency g.slots m
  let T := cavityTransmission g.slots F m
  let q (i : I) := thermalParameter (ω i) (T i) u
  have hw (i : I) := cavityFrequency_pos g.slots hs m i
  have hT (i : I) := (cavityTransmission_bounds g.slots F hs hm i).1
  have hq (i : I) : q i ∈ Ico (0 : ℝ) 1 := thermalParameter_bounds (hw i) (hT i) hu
  let f (α : IdleLaw.Word) := ENNReal.ofReal (scaledDebit s M α) * ENNReal.ofReal (conditional g m u α)
  have hsub : (∑' α : {α : IdleLaw.Word // part α I}, f α.val) = ∑' α, f α := by
    refine (tsum_subtype {α : IdleLaw.Word | part α I} f).trans ?_
    apply tsum_congr
    intro α
    by_cases hα : part α I <;> simp [Set.indicator, hα, f, conditional, hu.not_ge, I] at *
  change (∑' α, f α) = _
  rw [← hsub, ← (wordOnEquiv I).tsum_eq]
  have hweight (a : I → ℕ) :
      f (wordOnEquiv I a).val = ENNReal.ofReal (occupationEnergy (fun i => M * ω i) a) *
        ∏ i, ENNReal.ofReal (geometricOccupationWeight (q i) (a i)) := by
    unfold f
    rw [conditional_eq_geometric g hs hm hu (wordOnEquiv I a).property,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => geometricWeight_nonneg (hq i) _)]
    simp only [wordOnEquiv, Equiv.coe_fn_mk, wordOn_apply]
    unfold scaledDebit
    have ha : part (wordOn I a) I := (wordOnEquiv I a).property
    rw [← wordEnergy_eq (s := s) _ ha]
    simp only [occupationEnergy, Finset.mul_sum, mul_assoc, wordOn_apply]
    rfl
  simp_rw [hweight]
  rw [geometricProduct_first _ _ (fun i => mul_nonneg hM (hw i).le) hq]
  have hratio (i : I) : q i / (1 - q i) = T i / (Real.exp (u * ω i) - 1) :=
    thermalParameter_ratio (hw i) (hT i) hu
  simp_rw [hratio]
  rfl


/-- The charge ceiling gives a bounded extension of the literal debit to every word. -/
def cappedDebit (s : IdleLaw.Setting) (m : ℕ) (M : ℝ) (α : IdleLaw.Word) : ℝ :=
  min (M * IdleLaw.mass s m) (scaledDebit s M α)

/-- Expected scaled debit under the actual, rounded contact transition. -/
def actualMean (g : Gates F d) (m : ℕ) (M : ℝ) : ℝ :=
  ∑' α, scaledDebit s M α * transition g m α

/-- Expected charge-capped debit under the conditional temperature law. -/
def cappedMean (g : Gates F d) (m : ℕ) (M u : ℝ) : ℝ :=
  (∑' α, ENNReal.ofReal (cappedDebit s m M α) * ENNReal.ofReal (conditional g m u α)).toReal

private theorem cappedDebit_bounds (hs : 0 ≤ spacing s) {M : ℝ} (hM : 0 ≤ M) (m : ℕ)
    (α : IdleLaw.Word) : cappedDebit s m M α ∈ Icc (0 : ℝ) (M * IdleLaw.mass s m) :=
  ⟨le_min (mul_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hs))
    (mul_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hs)), min_le_left _ _⟩

private theorem cappedDebit_mul_transition (g : Gates F d) (hs : 0 ≤ spacing s) {M : ℝ}
    (hM : 0 ≤ M) (m : ℕ) (α : IdleLaw.Word) :
    cappedDebit s m M α * transition g m α = scaledDebit s M α * transition g m α := by
  by_cases ha : index α ≤ m
  · have ha' : scaledDebit s M α ≤ M * IdleLaw.mass s m :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hs) hM
    rw [cappedDebit, min_eq_right ha']
  · rw [transition_eq_zero_of_index_gt g (lt_of_not_ge ha), mul_zero, mul_zero]

private theorem cappedMoment_ennreal_le (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    (∑' α, ENNReal.ofReal (cappedDebit s m M α) * ENNReal.ofReal (conditional g m u α)) ≤
      ENNReal.ofReal (M * IdleLaw.mass s m) := by
  calc
    _ ≤ ∑' α, ENNReal.ofReal (M * IdleLaw.mass s m) * ENNReal.ofReal (conditional g m u α) :=
      ENNReal.tsum_le_tsum fun α => mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (cappedDebit_bounds hs.le hM m α).2) _
    _ = _ := by rw [ENNReal.tsum_mul_left, conditional_ofReal_tsum_one g hs hm u, mul_one]

private theorem cappedMean_bounded (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    cappedMean g m M u ∈ Icc (0 : ℝ) (M * IdleLaw.mass s m) := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold cappedMean
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (cappedMoment_ennreal_le g hs hm hM u)).trans_eq ?_
  exact ENNReal.toReal_ofReal (mul_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hs.le))

private theorem cappedMean_measurable (g : Gates F d) (m : ℕ) (M : ℝ) :
    Measurable (cappedMean g m M) := by
  let : Countable ModeIndex := countableModeIndex
  exact (Measurable.tsum fun α =>
    measurable_const.mul (conditional_measurable g m α).ennreal_ofReal).ennreal_toReal

private theorem integral_cappedMean (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {M : ℝ} (hM : 0 ≤ M) :
    (∫ u, cappedMean g m M u ∂cavityGaussianLaw d.rate (IdleLaw.mass s m)) =
      (∑' α, cappedDebit s m M α * gaussianWordMass g m α) := by
  let : Countable ModeIndex := countableModeIndex
  let μ := cavityGaussianLaw d.rate (IdleLaw.mass s m)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))
  let w (α : IdleLaw.Word) := ENNReal.ofReal (cappedDebit s m M α)
  let q (α : IdleLaw.Word) (u : ℝ) := ENNReal.ofReal (conditional g m u α)
  let p (u : ℝ) := ∑' α, w α * q α u
  have hq (α : IdleLaw.Word) : Measurable (q α) := (conditional_measurable g m α).ennreal_ofReal
  have hmeas : Measurable p := Measurable.tsum (fun α => measurable_const.mul (hq α))
  have hμ (α : IdleLaw.Word) : (∫⁻ u, q α u ∂μ) = ENNReal.ofReal (gaussianWordMass g m α) := by
    have hle : (∫⁻ u, q α u ∂μ) ≤ 1 := calc
      _ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun u =>
        (ENNReal.le_tsum (f := fun α => q α u) α).trans_eq (conditional_ofReal_tsum_one g hs hm u)
      _ = _ := by simp
    have he : (∫⁻ u, q α u ∂μ).toReal = gaussianWordMass g m α := by
      rw [← integral_toReal (hq α).aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [q, ENNReal.toReal_ofReal (conditional_nonneg g hs hm _ _), gaussianWordMass, μ]
    rw [← he, ENNReal.ofReal_toReal (hle.trans_lt ENNReal.one_lt_top).ne]
  have hqnonneg (α : IdleLaw.Word) : 0 ≤ gaussianWordMass g m α :=
    integral_nonneg fun u => conditional_nonneg g hs hm u α
  have hws : Summable (fun α => cappedDebit s m M α * gaussianWordMass g m α) :=
    Summable.of_nonneg_of_le (fun α => mul_nonneg (cappedDebit_bounds hs.le hM m α).1 (hqnonneg α))
      (fun α => mul_le_mul_of_nonneg_right (cappedDebit_bounds hs.le hM m α).2 (hqnonneg α))
      ((gaussianWordMass_hasSum_one g hs hm).mul_left _).summable
  change (∫ u, (p u).toReal ∂μ) = _
  rw [integral_toReal hmeas.aemeasurable (Eventually.of_forall fun u =>
        (cappedMoment_ennreal_le g hs hm hM u).trans_lt ENNReal.ofReal_lt_top),
      show (fun u => p u) = (fun u => ∑' α, w α * q α u) from rfl,
      lintegral_tsum (f := fun α u => w α * q α u)
        (fun α => (measurable_const.mul (hq α)).aemeasurable)]
  have hi (α : IdleLaw.Word) : (∫⁻ u, w α * q α u ∂μ) =
      ENNReal.ofReal (cappedDebit s m M α * gaussianWordMass g m α) := by
    rw [lintegral_const_mul _ (hq α), hμ, ← ENNReal.ofReal_mul (cappedDebit_bounds hs.le hM m α).1]
  simp_rw [hi]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun α => mul_nonneg (cappedDebit_bounds hs.le hM m α).1 (hqnonneg α)) hws,
    ENNReal.toReal_ofReal (tsum_nonneg fun α => mul_nonneg (cappedDebit_bounds hs.le hM m α).1 (hqnonneg α))]

/-- The L¹ trace estimate transfers the capped observable with its exact charge ceiling. -/
theorem actualMean_gaussian_error (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (htrace : traceLaw g m δ) :
    |actualMean g m M - ∫ u, cappedMean g m M u ∂cavityGaussianLaw d.rate (IdleLaw.mass s m)| ≤
      (M * IdleLaw.mass s m) * (2 * δ) := by
  let c := M * IdleLaw.mass s m
  let p := transition g m
  let q := gaussianWordMass g m
  let w := cappedDebit s m M
  have hdist : (∑' α, ENNReal.ofReal |p α - q α|) ≤ ENNReal.ofReal (2 * δ) := by
    unfold traceLaw at htrace
    simpa only [← gaussianWordMass_eq_canonical] using htrace
  have hp : HasSum p 1 := transition_hasSum_one g m (dimension_pos (d := d) m)
  have hq : HasSum q 1 := gaussianWordMass_hasSum_one g hs hm
  have hp₀ (α : IdleLaw.Word) : 0 ≤ p α := by unfold p transition; positivity
  have hq₀ (α : IdleLaw.Word) : 0 ≤ q α := integral_nonneg fun u => conditional_nonneg g hs hm u α
  have hw (α : IdleLaw.Word) := cappedDebit_bounds hs.le hM m α
  have hwp : Summable (fun α => w α * p α) :=
    Summable.of_nonneg_of_le (fun α => mul_nonneg (hw α).1 (hp₀ α))
      (fun α => mul_le_mul_of_nonneg_right (hw α).2 (hp₀ α)) (hp.mul_left c).summable
  have hwq : Summable (fun α => w α * q α) :=
    Summable.of_nonneg_of_le (fun α => mul_nonneg (hw α).1 (hq₀ α))
      (fun α => mul_le_mul_of_nonneg_right (hw α).2 (hq₀ α)) (hq.mul_left c).summable
  have hds : Summable (fun α => |p α - q α|) := by
    have hd : Summable (fun α => p α - q α) := hp.summable.sub hq.summable
    exact hd.abs
  have hdreal : (∑' α, |p α - q α|) ≤ 2 * δ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hδ),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hds]
    exact hdist
  rw [integral_cappedMean g hs hm hM, actualMean]
  simp_rw [← cappedDebit_mul_transition g hs.le hM m]
  change |(∑' α, w α * p α) - (∑' α, w α * q α)| ≤ c * (2 * δ)
  rw [← hwp.tsum_sub hwq]
  have hn := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using (hwp.sub hwq).abs)
      (f := fun α => w α * p α - w α * q α)
  simp only [Real.norm_eq_abs] at hn
  refine hn.trans ?_
  have hbound (α : IdleLaw.Word) : |w α * p α - w α * q α| ≤ c * |p α - q α| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw α).1]
    exact mul_le_mul_of_nonneg_right (hw α).2 (abs_nonneg _)
  have ht := (hwp.sub hwq).abs.tsum_le_tsum hbound (hds.mul_left c)
  rw [tsum_mul_left] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hdreal (mul_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hs.le)))


/-- Center the capped mixture by reflection. A quadratic comparison on the
central window incurs the exact Gaussian variance charge. -/
private theorem gaussianCentered_bound {rate E C K H ref : ℝ} (hr : 0 < rate) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hH : 0 ≤ H) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : ∀ u, f u ∈ Icc (0 : ℝ) C)
    (hcentral : ∀ u ∈ Ioo (rate * E) (3 * rate * E),
      |(f u + f (4 * rate * E - u)) / 2 - ref| ≤ K + H * (u - 2 * rate * E) ^ 2) :
    |(∫ u, f u ∂cavityGaussianLaw rate E) - ref| ≤
      K + H * (2 * rate) + (C + |ref|) * (2 * Real.exp (-(rate * E ^ 2 / 4))) := by
  let μ := cavityGaussianLaw rate E
  let c := 2 * rate * E
  let v := Real.toNNReal (2 * rate)
  let J := Ioo (rate * E) (3 * rate * E)
  let reflect (u : ℝ) := 4 * rate * E - u
  let g (u : ℝ) := (f u + f (reflect u)) / 2 - ref
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (gaussianReal c v))
  have hfI : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hcap u).1]; exact (hcap u).2)
  have hmap : μ.map reflect = μ := by
    change (gaussianReal c v).map (4 * rate * E - ·) = gaussianReal c v
    rw [gaussianReal_map_const_sub, show 4 * rate * E - c = c by unfold c; ring]
  have hpres : MeasurePreserving reflect μ μ := ⟨by unfold reflect; fun_prop, hmap⟩
  have hfR : Integrable (fun u => f (reflect u)) μ := hpres.integrable_comp_of_integrable hfI
  have hIntR : (∫ u, f (reflect u) ∂μ) = ∫ u, f u ∂μ := by
    calc
      _ = ∫ u, f u ∂(μ.map reflect) :=
        (integral_map hpres.measurable.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hmap]
  have havg : Integrable (fun u => (f u + f (reflect u)) / 2) μ := (hfI.add hfR).div_const 2
  have hg : Integrable g μ := havg.sub (integrable_const ref)
  have hgint : (∫ u, g u ∂μ) = (∫ u, f u ∂μ) - ref := by
    unfold g
    rw [integral_sub havg (integrable_const _), integral_div, integral_add hfI hfR, hIntR, integral_const]
    simp
  have hvar : (∫ u, (u - c) ^ 2 ∂μ) = 2 * rate := by
    change (∫ u, (u - c) ^ 2 ∂gaussianReal c v) = _
    have hv := variance_fun_id_gaussianReal (μ := c) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    exact hv.trans (Real.coe_toNNReal _ (by positivity))
  have hsq : Integrable (fun u => (u - c) ^ 2) μ := by
    by_contra hn
    rw [integral_undef hn] at hvar
    linarith
  have houtI : Integrable (Jᶜ.indicator (fun _ : ℝ => (C + |ref|))) μ :=
    (integrable_const _).indicator measurableSet_Ioo.compl
  have hmajor (u : ℝ) :
      |g u| ≤ K + H * (u - c) ^ 2 + Jᶜ.indicator (fun _ : ℝ => C + |ref|) u := by
    by_cases hu : u ∈ J
    · rw [Set.indicator_of_notMem (show u ∉ Jᶜ from not_not_intro hu), add_zero]
      exact hcentral u hu
    · rw [Set.indicator_of_mem (show u ∈ Jᶜ from hu)]
      have havg₀ : 0 ≤ (f u + f (reflect u)) / 2 := by linarith [(hcap u).1, (hcap (reflect u)).1]
      have havg₁ : (f u + f (reflect u)) / 2 ≤ C := by linarith [(hcap u).2, (hcap (reflect u)).2]
      have habs : |g u| ≤ C + |ref| :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg havg₀]; exact add_le_add_left havg₁ _)
      exact habs.trans (le_add_of_nonneg_left (add_nonneg hK (mul_nonneg hH (sq_nonneg _))))
  rw [← hgint]
  refine abs_integral_le_integral_abs.trans ((integral_mono hg.abs
    (((integrable_const K).add (hsq.const_mul H)).add houtI) hmajor).trans ?_)
  have hout : (∫ u, Jᶜ.indicator (fun _ : ℝ => C + |ref|) u ∂μ) = (C + |ref|) * μ.real Jᶜ := by
    rw [integral_indicator measurableSet_Ioo.compl, setIntegral_const, smul_eq_mul, mul_comm]
  change (∫ u, K + H * (u - c) ^ 2 + Jᶜ.indicator (fun _ : ℝ => C + |ref|) u ∂μ) ≤ _
  have hmain : Integrable (fun u => K + H * (u - c) ^ 2) μ :=
    (integrable_const K).add (hsq.const_mul H)
  have hsplit := integral_add hmain houtI
  have hsplit' := integral_add (integrable_const (μ := μ) K) (hsq.const_mul H)
  rw [hsplit, hsplit', integral_const_mul, hvar, integral_const, hout]
  have hμone : μ.real univ = 1 := by simp [Measure.real]
  rw [hμone, smul_eq_mul, one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (cavityGaussianLaw_window_tail hr hE)
    (add_nonneg hC (abs_nonneg _))) _

private theorem exp_pair_sub_two_le (z : ℝ) :
    Real.exp z + Real.exp (-z) - 2 ≤ z ^ 2 * Real.exp |z| := by
  let r := |z|
  have hr : 0 ≤ r := abs_nonneg _
  have h1 : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hr)
  have h2 : 0 ≤ 1 - Real.exp (-r) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  have hm : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2' : 1 - Real.exp (-r) ≤ r := by linarith only [Real.add_one_le_exp (-r)]
  have h1' : Real.exp r - 1 ≤ r * Real.exp r := by
    have he := mul_le_mul_of_nonneg_right h2' (Real.exp_pos r).le
    rwa [sub_mul, one_mul, mul_comm (Real.exp (-r)), hm] at he
  have h := mul_le_mul h1' h2' h2 (mul_nonneg hr (Real.exp_pos r).le)
  have hp : Real.exp r + Real.exp (-r) - 2 = (Real.exp r - 1) * (1 - Real.exp (-r)) := by
    linear_combination hm
  have he : Real.exp z + Real.exp (-z) - 2 = Real.exp r + Real.exp (-r) - 2 := by
    obtain hz | hz := le_total 0 z
    · simp [r, abs_of_nonneg hz]
    · rw [show r = -z from abs_of_nonpos hz, neg_neg, add_comm]
  rw [he, hp]
  exact h.trans_eq (by dsimp [r]; rw [← sq_abs z]; ring)

/-- Coefficient of the centered squared temperature offset for a main list. -/
def curvatureBudget (n : ℕ) (M wmax xlo xhi : ℝ) : ℝ :=
  n * M * wmax ^ 3 * (Real.exp xhi * (Real.exp xhi + 1) * Real.exp xhi /
    (Real.exp xlo - 1) ^ 3)

/-- The averaged thinned product means on opposite sides of the nominal
temperature have a uniform quadratic error on the positive band. -/
theorem productMean_reflection (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {M wmax xlo xhi : ℝ} (hM : 0 ≤ M) (hxlo : 0 < xlo)
    (hw : ∀ i : g.slots.I m, cavityFrequency g.slots m i ≤ wmax)
    (hx : ∀ u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m),
      ∀ i : g.slots.I m, u * cavityFrequency g.slots m i ∈ Icc xlo xhi)
    {u : ℝ} (hu : u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m)) :
    let c := 2 * d.rate * IdleLaw.mass s m
    |(productMean g m M u + productMean g m M (2 * c - u)) / 2 - productMean g m M c| ≤
      curvatureBudget (g.slots.I m).card M wmax xlo xhi * (u - c) ^ 2 := by
  let E := IdleLaw.mass s m
  let c := 2 * d.rate * E
  let R := 2 * c - u
  let J := Ioo (d.rate * E) (3 * d.rate * E)
  have hrE : 0 < d.rate * E :=
    mul_pos d.allowed.2.2.2.2.1.1 (mul_pos (Nat.cast_pos.mpr hm) hs)
  have hc : c ∈ J := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hR : R ∈ J := ⟨by dsimp [R, c]; linarith only [hu.2], by dsimp [R, c]; linarith only [hu.1]⟩
  let b := Real.exp xlo - 1
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr hxlo)
  let A := Real.exp xhi
  let D := A * (A + 1) * A / b ^ 3
  have hD : 0 ≤ D := div_nonneg (by dsimp [A]; positivity) (pow_nonneg hb.le _)
  let f (v : ℝ) (i : g.slots.I m) := M * cavityFrequency g.slots m i *
    (cavityTransmission g.slots F m i / (Real.exp (v * cavityFrequency g.slots m i) - 1))
  have hsumi : (productMean g m M u + productMean g m M R) / 2 - productMean g m M c =
      ∑ i, ((f u i + f R i) / 2 - f c i) := by
    simp only [productMean, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, f]
  change |(productMean g m M u + productMean g m M R) / 2 - productMean g m M c| ≤ _
  rw [hsumi]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : g.slots.I m, M * wmax ^ 3 * D * (u - c) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      let w := cavityFrequency g.slots m i
      let T := cavityTransmission g.slots F m i
      let a := Real.exp (c * w)
      let z := (u - c) * w
      let y := Real.exp z
      let iy := Real.exp (-z)
      have hw₀ : 0 < w := cavityFrequency_pos g.slots hs m i
      have hT := cavityTransmission_bounds g.slots F hs hm i
      have hy : y * iy = 1 := by dsimp [y, iy]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hplus : Real.exp (u * w) = a * y := by
        dsimp [a, y, z]
        rw [← Real.exp_add]
        congr 1
        ring
      have hminus : Real.exp (R * w) = a * iy := by
        dsimp [a, iy, z, R]
        rw [← Real.exp_add]
        congr 1
        ring
      have hp : b ≤ a * y - 1 := by
        rw [← hplus]
        exact sub_le_sub_right (Real.exp_le_exp.mpr (hx u hu i).1) _
      have hn : b ≤ a * iy - 1 := by
        rw [← hminus]
        exact sub_le_sub_right (Real.exp_le_exp.mpr (hx R hR i).1) _
      have h0 : b ≤ a - 1 := sub_le_sub_right (Real.exp_le_exp.mpr (hx c hc i).1) _
      have haA : a ≤ A := Real.exp_le_exp.mpr (hx c hc i).2
      have ha₀ : 0 ≤ a := (Real.exp_pos _).le
      have hzA : |z| ≤ xhi := by
        apply abs_le.mpr
        have hzu := (hx u hu i).2
        have hzc := (hx c hc i).2
        have hulo := (hx u hu i).1
        have hclo := (hx c hc i).1
        change u * w ≤ xhi at hzu
        change c * w ≤ xhi at hzc
        change xlo ≤ u * w at hulo
        change xlo ≤ c * w at hclo
        constructor <;> dsimp [z] <;> nlinarith only [hzu, hzc, hulo, hclo, hxlo]
      have hnum₀ : 0 ≤ y + iy - 2 := by
        have h := Real.add_one_le_exp z
        have h' := Real.add_one_le_exp (-z)
        linarith only [h, h']
      have hnum : y + iy - 2 ≤ z ^ 2 * A :=
        (exp_pair_sub_two_le z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hzA) (sq_nonneg _))
      let den := (a * y - 1) * (a * iy - 1) * (a - 1)
      have hden : b ^ 3 ≤ den := by
        unfold den
        rw [pow_succ, pow_two]
        exact mul_le_mul (mul_le_mul hp hn hb.le (hb.le.trans hp)) h0 hb.le
          (mul_nonneg (hb.le.trans hp) (hb.le.trans hn))
      have hden₀ : 0 < den := (pow_pos hb _).trans_le hden
      have he :
          (f u i + f R i) / 2 - f c i =
            M * w * T / 2 * (a * (a + 1) * (y + iy - 2) / den) := by
        change (M * w * (T / (Real.exp (u * w) - 1)) +
          M * w * (T / (Real.exp (R * w) - 1))) / 2 - M * w * (T / (a - 1)) = _
        rw [hplus, hminus]
        unfold den
        field_simp [(hb.trans_le hp).ne', (hb.trans_le hn).ne', (hb.trans_le h0).ne']
        linear_combination (-2 * M * T * a ^ 2) * hy
      rw [he, abs_of_nonneg (mul_nonneg (div_nonneg
        (mul_nonneg (mul_nonneg hM hw₀.le) hT.1) (by norm_num))
        (div_nonneg (mul_nonneg (mul_nonneg ha₀ (by positivity)) hnum₀) hden₀.le))]
      have hratio : a * (a + 1) * (y + iy - 2) / den ≤ D * z ^ 2 := by
        have hmul : a * (a + 1) * (y + iy - 2) ≤ A * (A + 1) * (z ^ 2 * A) :=
          mul_le_mul (mul_le_mul haA (add_le_add_left haA 1) (by positivity) (Real.exp_pos _).le)
            hnum hnum₀ (by dsimp [A]; positivity)
        calc
          _ ≤ A * (A + 1) * (z ^ 2 * A) / b ^ 3 :=
            div_le_div₀ (by dsimp [A]; positivity) hmul (pow_pos hb _) hden
          _ = _ := by unfold D; ring
      have hMw : M * w * T / 2 ≤ M * w := by
        have hh := mul_le_mul_of_nonneg_left hT.2 (mul_nonneg hM hw₀.le)
        rw [mul_one] at hh
        linarith only [hh, show 0 ≤ M * w from mul_nonneg hM hw₀.le]
      calc
        _ ≤ (M * w) * (D * z ^ 2) :=
          mul_le_mul hMw hratio (by positivity) (mul_nonneg hM hw₀.le)
        _ = M * w ^ 3 * D * (u - c) ^ 2 := by unfold z; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₀.le (hw i) _) hM) hD)
          (sq_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      unfold curvatureBudget D A b
      ring


private theorem productMean_nonneg (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {M u : ℝ} (hM : 0 ≤ M) (hu : 0 < u) : 0 ≤ productMean g m M u := by
  apply Finset.sum_nonneg
  intro i _
  have hw := cavityFrequency_pos g.slots hs m i
  exact mul_nonneg (mul_nonneg hM hw.le) (div_nonneg (cavityTransmission_bounds g.slots F hs hm i).1
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hu hw))).le)

/-- Finite mass-drift comparison for the actual trace. The sole
uncapping input is a first moment of the charge-exceeding product tail,
uniformly on the central positive-temperature window. -/
theorem actualMean_productMean_error_of_tail (g : Gates F d) (hs : 0 < spacing s)
    {m : ℕ} (hm : 0 < m) {M δ K wmax xlo xhi : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hwmax : 0 ≤ wmax) (hxlo : 0 < xlo)
    (htrace : traceLaw g m δ)
    (hw : ∀ i : g.slots.I m, cavityFrequency g.slots m i ≤ wmax)
    (hx : ∀ u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m),
      ∀ i : g.slots.I m, u * cavityFrequency g.slots m i ∈ Icc xlo xhi)
    (htail : ∀ u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m),
      (∑' α, (if m < index α then ENNReal.ofReal (scaledDebit s M α) else 0) *
        ENNReal.ofReal (conditional g m u α)) ≤ ENNReal.ofReal K) :
    let E := IdleLaw.mass s m
    let c := 2 * d.rate * E
    |actualMean g m M - productMean g m M c| ≤
      (M * E) * (2 * δ) + K + curvatureBudget (g.slots.I m).card M wmax xlo xhi * (2 * d.rate) +
        (M * E + |productMean g m M c|) * (2 * Real.exp (-(d.rate * E ^ 2 / 4))) := by
  let E := IdleLaw.mass s m
  let c := 2 * d.rate * E
  let J := Ioo (d.rate * E) (3 * d.rate * E)
  let H := curvatureBudget (g.slots.I m).card M wmax xlo xhi
  have hr := d.allowed.2.2.2.2.1.1
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr hm) hs
  have hrE := mul_pos hr hE
  have hH : 0 ≤ H := by
    have hb : 0 < Real.exp xlo - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hxlo)
    unfold H curvatureBudget
    positivity
  have hcap (u : ℝ) (hu : u ∈ J) : |cappedMean g m M u - productMean g m M u| ≤ K := by
    have hu₀ : 0 < u := hrE.trans hu.1
    let p (α : IdleLaw.Word) := ENNReal.ofReal (conditional g m u α)
    let f (α : IdleLaw.Word) := ENNReal.ofReal (scaledDebit s M α)
    let w (α : IdleLaw.Word) := ENNReal.ofReal (cappedDebit s m M α)
    let t (α : IdleLaw.Word) := if m < index α then f α else 0
    have hm₀ := productMean_nonneg g hs hm hM hu₀
    have hc₀ := (cappedMean_bounded g hs hm hM u).1
    have hsum : (∑' α, w α * p α) = ENNReal.ofReal (cappedMean g m M u) :=
      (ENNReal.ofReal_toReal ((cappedMoment_ennreal_le g hs hm hM u).trans_lt
        ENNReal.ofReal_lt_top).ne).symm
    have hl : cappedMean g m M u ≤ productMean g m M u := by
      rw [← ENNReal.ofReal_le_ofReal_iff hm₀, ← hsum, ← conditional_firstMoment g hs hm hM hu₀]
      exact ENNReal.tsum_le_tsum fun α =>
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _
    have hh : productMean g m M u ≤ cappedMean g m M u + K := by
      rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg hc₀ hK),
        ← conditional_firstMoment g hs hm hM hu₀]
      calc
        _ ≤ ∑' α, (w α * p α + t α * p α) := by
          apply ENNReal.tsum_le_tsum
          intro α
          change f α * p α ≤ _
          by_cases ha : m < index α
          · simp only [t, ite_eq_left ha]
            exact le_add_of_nonneg_left bot_le
          · have he : cappedDebit s m M α = scaledDebit s M α := by
              unfold cappedDebit scaledDebit
              exact min_eq_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_not_gt ha)) hs.le) hM)
            simp [t, ha, w, f, he]
        _ ≤ ENNReal.ofReal (cappedMean g m M u) + ENNReal.ofReal K := by
          rw [ENNReal.tsum_add, hsum]
          exact add_le_add_right (htail u hu) _
        _ = _ := (ENNReal.ofReal_add hc₀ hK).symm
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [hh]
  have hg := gaussianCentered_bound hr hE.le (mul_nonneg hM hE.le) hK hH
    (cappedMean_measurable g m M) (cappedMean_bounded g hs hm hM)
    (ref := productMean g m M c) (fun u hu => by
      have hR : (4 * d.rate * E - u) ∈ J := ⟨
        by linarith only [hu.2], by linarith only [hu.1]⟩
      have he := productMean_reflection g hs hm hM hxlo hw hx hu
      dsimp only at he
      rw [show 2 * (2 * d.rate * E) - u = 4 * d.rate * E - u by ring] at he
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hcap u hu)
      obtain ⟨h₃, h₄⟩ := abs_le.mp (hcap _ hR)
      obtain ⟨h₅, h₆⟩ := abs_le.mp he
      exact abs_le.mpr ⟨by linarith only [h₁, h₃, h₅], by linarith only [h₂, h₄, h₆]⟩)
  have ht := actualMean_gaussian_error g hs hm hM hδ htrace
  exact (abs_sub_le _ (∫ u, cappedMean g m M u ∂cavityGaussianLaw d.rate E) _).trans
    (by linarith only [ht, hg])


/-- Chernoff budget for the first thinned debit moment lost at the charge cap. -/
def capTailBudget (g : Gates F d) (m : ℕ) (M : ℝ) : ℝ :=
  let E := IdleLaw.mass s m
  let t := d.rate * E / 4
  M / t * Real.exp (-t * E) * (2 : ℝ) ^ (g.slots.I m).card

/-- On the central positive-temperature window, thinning cannot increase
charge. The lost first moment is controlled by the unthinned tilted product. -/
theorem conditional_capTail_le (g : Gates F d) (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {M u : ℝ} (hM : 0 ≤ M)
    (hu : u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m)) :
    (∑' α, (if m < index α then ENNReal.ofReal (scaledDebit s M α) else 0) *
      ENNReal.ofReal (conditional g m u α)) ≤ ENNReal.ofReal (capTailBudget g m M) := by
  let I := g.slots.I m
  let ω := cavityFrequency g.slots m
  let E := IdleLaw.mass s m
  let t := d.rate * E / 4
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr hm) hs
  have ht : 0 < t := div_pos (mul_pos d.allowed.2.2.2.2.1.1 hE) (by norm_num)
  have hu₀ : 0 < u := (mul_pos d.allowed.2.2.2.2.1.1 hE).trans hu.1
  have htt : 2 * t ≤ u / 2 := by dsimp [t]; linarith only [hu.1]
  have htu : 2 * t < u := by linarith only [htt, hu₀]
  have hw (i : I) := cavityFrequency_pos g.slots hs m i
  let f (α : IdleLaw.Word) := if m < index α then ENNReal.ofReal (scaledDebit s M α) else 0
  let p (a : I → ℕ) := thermalOccupationProduct ω u a
  let Q (a : I → ℕ) (α : IdleLaw.Word) := ENNReal.ofReal ‖emitted s F m (wordOn I a) α‖ ^ 2
  let G (a : I → ℕ) := M / t * Real.exp (-t * E) * Real.exp ((2 * t) * occupationEnergy ω a)
  have hcond (α : IdleLaw.Word) :
      ENNReal.ofReal (conditional g m u α) = ∑' a, p a * Q a α :=
    (conditional_eq_thermal_thinning g hs hm hu₀ α).symm
  have hsQ (a : I → ℕ) : (∑' α, Q a α) = 1 := by
    have hpart : part (wordOn I a) I := (wordOnEquiv I a).property
    have hs' := emitted_hasSum_one (F := F) m hpart
      (fun i hi => mul_pos hE (hw ⟨i, hi⟩))
    simp only [Q, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs'.summable,
      hs'.tsum_eq, ENNReal.ofReal_one]
  have hdom (a : I → ℕ) (α : IdleLaw.Word) :
      f α * (p a * Q a α) ≤ ENNReal.ofReal (G a) * (p a * Q a α) := by
    by_cases ha : m < index α
    · by_cases hle : α ≤ wordOn I a
      · have hindex : index α ≤ index (wordOn I a) :=
          Finsupp.sum_le_sum_index hle (fun i _ _ _ h => Nat.mul_le_mul_left i.2 h) (fun _ _ => Nat.mul_zero _)
        have hpart : part (wordOn I a) I := (wordOnEquiv I a).property
        have he : occupationEnergy ω a = IdleLaw.mass s (index (wordOn I a)) := by
          change occupationEnergy (fun i : I => IdleLaw.mass s i.val.2) a = _
          simpa only [wordOn_apply] using wordEnergy_eq (s := s) _ hpart
        let v := occupationEnergy ω a
        have hαv : IdleLaw.mass s (index α) ≤ v := by
          rw [show v = IdleLaw.mass s (index (wordOn I a)) from he]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hindex) hs.le
        have hEv : E ≤ v := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha.le) hs.le).trans hαv
        have hev : t * v ≤ Real.exp (t * v) := by linarith only [Real.add_one_le_exp (t * v)]
        have hexp₁ : Real.exp (t * v) ≤ Real.exp (-t * E) * Real.exp ((2 * t) * v) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_le_mul_of_nonneg_left hEv ht.le]
        have hdebit : scaledDebit s M α ≤ G a := calc
          _ ≤ M * v := mul_le_mul_of_nonneg_left hαv hM
          _ = M / t * (t * v) := by field_simp
          _ ≤ M / t * Real.exp (t * v) := mul_le_mul_of_nonneg_left hev (div_nonneg hM ht.le)
          _ ≤ G a := (mul_le_mul_of_nonneg_left hexp₁ (div_nonneg hM ht.le)).trans_eq (by
            unfold G v
            ring)
        simp only [f, ite_eq_left ha]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hdebit) _
      · simp [Q, IdleLaw.emitted, hle]
    · simp [f, ha]
  change (∑' α, f α * ENNReal.ofReal (conditional g m u α)) ≤ _
  simp_rw [hcond, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  calc
    _ ≤ ∑' a, ∑' α, ENNReal.ofReal (G a) * (p a * Q a α) :=
      ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum (hdom a)
    _ = ∑' a, ENNReal.ofReal (G a) * p a := by
      apply tsum_congr
      intro a
      simp_rw [← mul_assoc, ENNReal.tsum_mul_left, hsQ, mul_one]
    _ = ENNReal.ofReal (M / t * Real.exp (-t * E) *
          ∏ i, (1 - Real.exp (-u * ω i)) / (1 - Real.exp (-(u - 2 * t) * ω i))) := by
      simp_rw [G, ENNReal.ofReal_mul (mul_nonneg (div_nonneg hM ht.le) (Real.exp_pos _).le),
        mul_assoc, p, ← mul_assoc (2 : ℝ) t]
      rw [ENNReal.tsum_mul_left, thermalOccupationProduct_mgf ω hw hu₀ htu,
        ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hM ht.le) (Real.exp_pos _).le)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg hM ht.le) (Real.exp_pos _).le)
      rw [← Fintype.card_coe I, ← Finset.card_univ (α := I), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => div_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hu₀.le) (hw i).le)))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sub_nonneg.mpr htu.le)) (hw i).le))))
        (fun i _ => geometric_tilt_ratio_le_two (hw i) hu₀ htt)


/-- Literal main-list one-contact mass drift at the native mesh. The
positive debit is compared with the nominal thinned geometric mean.
The bound displays the rounding, cap-tail, centered temperature and
exterior Gaussian charges separately. -/
theorem main_actualMean_productMean_error (g : Gates F d) (hM : 0 < s.2.1)
    (hL : 0 < length₂ s) {m : ℕ} (hmain : main d m) :
    let M := s.2.1
    let E := IdleLaw.mass s m
    let xlo := d.rate * d.x₀ * d.low
    let xhi := 6 * d.rate * d.high
    let c := 2 * d.rate * E
    |actualMean g m M - productMean g m M c| ≤
      (M * E) * (2 * cavityTraceBudget g m d.rate (d.x₀ * d.low)) + capTailBudget g m M +
      curvatureBudget (g.slots.I m).card M (d.high / M) xlo xhi * (2 * d.rate) +
      (M * E + |productMean g m M c|) * (2 * Real.exp (-(d.rate * E ^ 2 / 4))) := by
  let M := s.2.1
  let E := IdleLaw.mass s m
  let xlo := d.rate * d.x₀ * d.low
  let xhi := 6 * d.rate * d.high
  let δ := d.x₀ * d.low
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hM hL)
  have hr := d.allowed.2.2.2.2.1.1
  have hx₀ := d.allowed.2.2.2.1.1
  have hlo := d.allowed.2.1
  have hhi := hlo.trans d.allowed.2.2.1
  have hδ : 0 < δ := mul_pos hx₀ hlo
  have hxlo : 0 < xlo := mul_pos (mul_pos hr hx₀) hlo
  have hE : 0 < E := (mul_pos hx₀ hM).trans_le hmain.1
  have hm : 0 < m := by
    by_contra! hz
    change 0 < IdleLaw.mass s m at hE
    rw [Nat.eq_zero_of_le_zero hz, IdleLaw.mass, Nat.cast_zero, zero_mul] at hE
    exact (lt_irrefl _ hE)
  have hfreq (i : g.slots.I m) : M * cavityFrequency g.slots m i ∈ Icc d.low d.high := by
    have hi := ((g.slots.bands m i.val).mp i.property).2
    rw [ite_eq_left hmain] at hi
    exact hi.2
  have hmin (i : g.slots.I m) : δ ≤ E * cavityFrequency g.slots m i := by
    have hω := cavityFrequency_pos g.slots hs m i
    calc
      δ ≤ d.x₀ * (M * cavityFrequency g.slots m i) :=
        mul_le_mul_of_nonneg_left (hfreq i).1 hx₀.le
      _ = (d.x₀ * M) * cavityFrequency g.slots m i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmain.1 hω.le
  have hmax (i : g.slots.I m) : E * cavityFrequency g.slots m i ≤ 2 * d.high := by
    have hω := cavityFrequency_pos g.slots hs m i
    calc
      _ ≤ (2 * M) * cavityFrequency g.slots m i := mul_le_mul_of_nonneg_right hmain.2 hω.le
      _ = 2 * (M * cavityFrequency g.slots m i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfreq i).2 (by norm_num)
  have hw (i : g.slots.I m) : cavityFrequency g.slots m i ≤ d.high / M :=
    (le_div_iff₀ hM).mpr (by simpa only [mul_comm] using (hfreq i).2)
  have hband (u : ℝ) (hu : u ∈ Ioo (d.rate * E) (3 * d.rate * E)) (i : g.slots.I m) :
      u * cavityFrequency g.slots m i ∈ Icc xlo xhi := by
    have hω := cavityFrequency_pos g.slots hs m i
    refine ⟨?_, ?_⟩
    · calc
        xlo = d.rate * δ := by unfold xlo δ; ring
        _ ≤ d.rate * (E * cavityFrequency g.slots m i) := mul_le_mul_of_nonneg_left (hmin i) hr.le
        _ = d.rate * E * cavityFrequency g.slots m i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hu.1.le hω.le
    · calc
        _ ≤ 3 * d.rate * E * cavityFrequency g.slots m i := mul_le_mul_of_nonneg_right hu.2.le hω.le
        _ = (3 * d.rate) * (E * cavityFrequency g.slots m i) := by ring
        _ ≤ (3 * d.rate) * (2 * d.high) := mul_le_mul_of_nonneg_left (hmax i) (by positivity)
        _ = xhi := by unfold xhi; ring
  have htrace := stationaryCavity_traceLaw g hs hm (Or.inl hmain) hr hδ (fun i hi => hmin ⟨i, hi⟩)
  have htrace₀ : 0 ≤ cavityTraceBudget g m d.rate δ := by
    unfold cavityTraceBudget
    have hd : 0 < 1 - Real.exp (-(d.rate * δ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hr hδ)))
    positivity
  have hK : 0 ≤ capTailBudget g m M := by
    unfold capTailBudget
    positivity
  exact actualMean_productMean_error_of_tail g hs hm hM.le htrace₀ hK (div_nonneg hhi.le hM.le)
    hxlo htrace hw hband (fun _ hu => conditional_capTail_le g hs hm hM.le hu)

end QG.Scalar.Microscopic.MainMassDrift
