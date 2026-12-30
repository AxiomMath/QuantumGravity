import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Moments.Variance
import QG.Scalar.BlackHoles.Evaporation.Observations.Menu

/-! Finite preselection estimates for one set of shared energy mixers.
The variance bound for the chosen mixer law is made explicit when used. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Microscopic

/-- The compact complex unitary group at one energy. -/
abbrev LevelMixer (dimension : ℕ) := Matrix.unitaryGroup (Fin dimension) ℂ

instance levelMixer_topologicalGroup (dimension : ℕ) : IsTopologicalGroup (LevelMixer dimension) where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    apply Continuous.subtype_mk
    change Continuous (fun g : LevelMixer dimension => g.valᴴ)
    exact continuous_subtype_val.matrix_conjTranspose

instance levelMixer_compactSpace (dimension : ℕ) : CompactSpace (LevelMixer dimension) := by
  apply isCompact_iff_compactSpace.mp
  have hcompact : IsCompact ((Metric.closedBall (0 : ℂ) 1).matrix :
      Set (Matrix (Fin dimension) (Fin dimension) ℂ)) := (isCompact_closedBall _ _).matrix
  refine hcompact.of_isClosed_subset ?_ ?_
  · have hclosed : IsClosed {A : Matrix (Fin dimension) (Fin dimension) ℂ | A * Aᴴ = 1} :=
      isClosed_eq (continuous_id.mul continuous_id.matrix_conjTranspose) continuous_const
    have he : (LevelMixer dimension : Set (Matrix (Fin dimension) (Fin dimension) ℂ)) =
        {A | A * Aᴴ = 1} := by
      ext A
      change A ∈ Matrix.unitaryGroup (Fin dimension) ℂ ↔ _
      rw [Matrix.mem_unitaryGroup_iff]
      rfl
    exact he ▸ hclosed
  · intro A hA i j
    exact Metric.mem_closedBall.mpr (by
      simpa only [dist_zero_right] using entry_norm_bound_of_unitary hA i j)

instance levelMixer_secondCountableTopology (dimension : ℕ) :
    SecondCountableTopology (LevelMixer dimension) :=
  @secondCountableTopology_induced (LevelMixer dimension) (Matrix (Fin dimension) (Fin dimension) ℂ)
    inferInstance (inferInstanceAs (SecondCountableTopology (Fin dimension → Fin dimension → ℂ)))
    Subtype.val

instance levelMixer_measurableSpace (dimension : ℕ) : MeasurableSpace (LevelMixer dimension) :=
  borel _

instance levelMixer_borelSpace (dimension : ℕ) : BorelSpace (LevelMixer dimension) :=
  ⟨rfl⟩

private def levelMixer_univ (dimension : ℕ) : PositiveCompacts (LevelMixer dimension) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Normalized Haar measure at one energy. -/
def levelMixerHaar (dimension : ℕ) : Measure (LevelMixer dimension) :=
  Measure.haarMeasure (levelMixer_univ dimension)

instance levelMixerHaar_isProbability (dimension : ℕ) :
    IsProbabilityMeasure (levelMixerHaar dimension) :=
  ⟨Measure.haarMeasure_self (K₀ := levelMixer_univ dimension)⟩

instance levelMixerHaar_isHaar (dimension : ℕ) :
    Measure.IsHaarMeasure (levelMixerHaar dimension) :=
  Measure.isHaarMeasure_haarMeasure (levelMixer_univ dimension)

/-- One mixer per level, reused on every occurrence of that level. -/
abbrev MixerTuple {Level : Type*} (dimension : Level → ℕ) := ∀ s, LevelMixer (dimension s)

/-- Product Haar probability on any finite choice of reached energies. -/
def mixerTupleHaar {Level : Type*} [Fintype Level] (dimension : Level → ℕ) :
    Measure (MixerTuple dimension) :=
  Measure.pi (fun s => levelMixerHaar (dimension s))

instance mixerTupleHaar_isProbability {Level : Type*} [Fintype Level] (dimension : Level → ℕ) :
    IsProbabilityMeasure (mixerTupleHaar dimension) :=
  Measure.pi.instIsProbabilityMeasure _

private def levelMixerConjugate (d : ℕ) : LevelMixer d →* LevelMixer d where
  toFun := Matrix.UnitaryGroup.map_star
  map_one' := by
    apply Subtype.ext
    ext i j
    simp [Matrix.one_apply]
  map_mul' u v := by
    apply Subtype.ext
    ext i j
    simp [Matrix.mul_apply]

/-- Conjugation on one level preserves its normalized Haar measure. -/
theorem levelMixerHaar_measurePreserving_conj (d : ℕ) :
    MeasurePreserving (Matrix.UnitaryGroup.map_star : LevelMixer d → LevelMixer d)
      (levelMixerHaar d) (levelMixerHaar d) := by
  apply MonoidHom.measurePreserving (f := levelMixerConjugate d)
  · apply Continuous.subtype_mk
    exact continuous_subtype_val.matrix_map continuous_star
  · intro u
    refine ⟨Matrix.UnitaryGroup.map_star u, ?_⟩
    change Matrix.UnitaryGroup.map_star (Matrix.UnitaryGroup.map_star u) = u
    apply Subtype.ext
    change (u.val.map star).map star = u.val
    ext i j
    simp only [Matrix.map_apply, star_star]
  · rfl

/-- The reverse copy of a tuple has the same product Haar law. -/
theorem mixerTupleHaar_measurePreserving_conj {Level : Type*} [Fintype Level]
    (dimension : Level → ℕ) :
    MeasurePreserving (fun u : MixerTuple dimension => fun s => Matrix.UnitaryGroup.map_star (u s))
      (mixerTupleHaar dimension) (mixerTupleHaar dimension) :=
  measurePreserving_pi _ _ (fun s => levelMixerHaar_measurePreserving_conj (dimension s))

instance mixerTupleHaar_isMulLeftInvariant {Level : Type*} [Fintype Level] (dimension : Level → ℕ) :
    (mixerTupleHaar dimension).IsMulLeftInvariant where
  map_mul_left_eq_self a :=
    (measurePreserving_pi _ _ (fun s => measurePreserving_mul_left _ (a s))).map_eq

/-- The scalar-phase cancellation used for distinct strict source sets:
translation of one coordinate can negate a cross term without changing
its Haar integral. -/
theorem mixerTupleHaar_integral_cross_eq_zero {Level E : Type*} [Fintype Level]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {dimension : Level → ℕ}
    (cross : MixerTuple dimension → E) (flip : MixerTuple dimension)
    (hodd : ∀ z, cross (flip * z) = -cross z) :
    (∫ z, cross z ∂mixerTupleHaar dimension) = 0 :=
  integral_eq_zero_of_mul_left_eq_neg hodd

/-- The product distance formed from the Hilbert--Schmidt norms of matrix differences. -/
def mixerTupleDistance {Level : Type*} [Fintype Level] {dimension : Level → ℕ}
    (u v : MixerTuple dimension) : ℝ :=
  Real.sqrt (∑ s, ‖(u s).val - (v s).val‖ ^ 2)

/-- The Hilbert--Schmidt difference at one level is bounded by the product
difference. This uses no factor for the number of levels. -/
theorem mixerTupleDistance_level_le {Level : Type*} [Fintype Level] {dimension : Level → ℕ}
    (u v : MixerTuple dimension) (s : Level) :
    ‖(u s).val - (v s).val‖ ≤ mixerTupleDistance u v := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum
    (f := fun j : Level => ‖(u j).val - (v j).val‖ ^ 2)
    (fun j _ => sq_nonneg ‖(u j).val - (v j).val‖) (Finset.mem_univ s)

/-- The prescribed entrywise conjugation for the reverse copy preserves
the product distance. -/
theorem mixerTupleDistance_conj {Level : Type*} [Fintype Level] {dimension : Level → ℕ}
    (u v : MixerTuple dimension) :
    mixerTupleDistance (fun s => Matrix.UnitaryGroup.map_star (u s))
      (fun s => Matrix.UnitaryGroup.map_star (v s)) =
      mixerTupleDistance u v := by
  unfold mixerTupleDistance
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  change ‖(u s).val.map star - (v s).val.map star‖ = _
  have he : (u s).val.map star - (v s).val.map star =
      ((u s).val - (v s).val).map star := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, star_sub]
  rw [he]
  exact Matrix.frobenius_norm_map_eq _ _ norm_star

/-- The exact variance premise needed from the compact-group spectral-gap
argument, in the normalization of Volume V. It is a proposition over the
actual product of Haar probability measures. -/
def MixerTupleVarianceBound {Level : Type*} [Fintype Level] (dimension : Level → ℕ)
    (floor : ℝ) : Prop :=
  ∀ (test : MixerTuple dimension → ℝ) (A : ℝ),
    0 ≤ A →
    MemLp test 2 (mixerTupleHaar dimension) →
    (∀ u v, |test u - test v| ≤ A * mixerTupleDistance u v) →
    variance test (mixerTupleHaar dimension) ≤ 2 * A ^ 2 / floor


private def mixerSignChange {d : ℕ} (j : Fin d) : LevelMixer d := by
  let ε (i : Fin d) : ℂ := if i = j then -1 else 1
  refine ⟨Matrix.diagonal ε, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i k
  by_cases hik : i = k
  · subst k
    by_cases h : i = j <;> simp [ε, h]
  · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hik]

private def mixerPermutation {d : ℕ} (π : Equiv.Perm (Fin d)) : LevelMixer d := by
  refine ⟨π.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

section FirstMoment

variable {d : ℕ}

private abbrev MixerMatrix := Matrix (Fin d) (Fin d) ℂ

private local instance mixerMatrixContinuousENorm : ContinuousENorm (MixerMatrix (d := d)) :=
  SeminormedAddGroup.toContinuousENorm


private theorem mixerConjugation_continuous (F : MixerMatrix (d := d)) :
    Continuous (fun u : LevelMixer d => u.val * F * u.valᴴ) :=
  (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.matrix_conjTranspose

/-- The average of a single conjugation on the Haar group commutes with all
matrices of the same unitary group. -/
theorem levelMixerHaar_average_conjugation_invariant (F : MixerMatrix (d := d)) (v : LevelMixer d) :
    let M := ∫ u : LevelMixer d, u.val * F * u.valᴴ ∂levelMixerHaar d
    v.val * M * v.valᴴ = M := by
  let f (u : LevelMixer d) := u.val * F * u.valᴴ
  let conjugation :=
    ContinuousLinearMap.mulLeftRight ℂ (MixerMatrix (d := d)) v.val v.valᴴ
  have hf : Integrable f (levelMixerHaar d) :=
    (mixerConjugation_continuous F).integrable_of_hasCompactSupport (.of_compactSpace _)
  change conjugation (∫ u, f u ∂levelMixerHaar d) = _
  rw [← conjugation.integral_comp_comm hf]
  calc
    _ = ∫ u : LevelMixer d, f (v * u) ∂levelMixerHaar d := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [f, conjugation, ContinuousLinearMap.mulLeftRight_apply,
        Matrix.UnitaryGroup.mul_val, Matrix.conjTranspose_mul, mul_assoc]
    _ = _ := integral_mul_left_eq_self f v

private theorem mixerMatrix_trace_integral (F : MixerMatrix (d := d)) :
    Matrix.trace (∫ u : LevelMixer d, u.val * F * u.valᴴ ∂levelMixerHaar d) =
      Matrix.trace F := by
  let traceMap : MixerMatrix (d := d) →L[ℂ] ℂ :=
    ⟨Matrix.traceLinearMap (Fin d) ℂ ℂ, continuous_id.matrix_trace⟩
  let f (u : LevelMixer d) := u.val * F * u.valᴴ
  have hi : Integrable f (levelMixerHaar d) :=
    (mixerConjugation_continuous F).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpoint (u : LevelMixer d) : traceMap (f u) = Matrix.trace F := by
    change Matrix.trace (u.val * F * u.valᴴ) = Matrix.trace F
    rw [Matrix.trace_mul_cycle]
    rw [show u.valᴴ * u.val = 1 from Matrix.UnitaryGroup.star_mul_self u, one_mul]
  calc
    _ = traceMap (∫ u, f u ∂levelMixerHaar d) := rfl
    _ = ∫ u, traceMap (f u) ∂levelMixerHaar d := (traceMap.integral_comp_comm hi).symm
    _ = _ := by simp only [hpoint, integral_const, probReal_univ, one_smul]

/-- The one-copy Haar twirl at one level is the normalized trace times the
identity. This does not require the compact-group variance estimate. -/
theorem levelMixerHaar_average_conjugation (F : MixerMatrix (d := d)) :
    (∫ u : LevelMixer d, u.val * F * u.valᴴ ∂levelMixerHaar d) =
      (Matrix.trace F / (d : ℂ)) • (1 : MixerMatrix (d := d)) := by
  let M := ∫ u : LevelMixer d, u.val * F * u.valᴴ ∂levelMixerHaar d
  have hcomm (v : LevelMixer d) : v.val * M = M * v.val := by
    have h := congrArg (fun A : MixerMatrix (d := d) => A * v.val)
      (levelMixerHaar_average_conjugation_invariant F v)
    change (v.val * M * v.valᴴ) * v.val = M * v.val at h
    simpa only [mul_assoc, show v.valᴴ * v.val = 1 from Matrix.UnitaryGroup.star_mul_self v,
      mul_one] using h
  have hoff (i j : Fin d) (hij : i ≠ j) : M i j = 0 := by
    let ε (k : Fin d) : ℂ := if k = i then -1 else 1
    have h := congrArg (fun A : MixerMatrix (d := d) => A i j) (hcomm (mixerSignChange i))
    change (Matrix.diagonal ε * M) i j = (M * Matrix.diagonal ε) i j at h
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hneg : -M i j = M i j := by
      simpa [ε, Ne.symm hij] using h
    linear_combination -hneg / 2
  have hdiag (i j : Fin d) : M i i = M j j := by
    let π := Equiv.swap i j
    have h := congrArg (fun A : MixerMatrix (d := d) => A i j) (hcomm (mixerPermutation π))
    change (π.permMatrix ℂ * M) i j = (M * π.permMatrix ℂ) i j at h
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at h
    simpa [π, Matrix.submatrix_apply] using h.symm
  change M = _
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    apply (eq_div_iff hd).2
    rw [← mixerMatrix_trace_integral F]
    change M i i * (d : ℂ) = ∑ k, M k k
    simp only [hdiag _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_comm _ _
  · simp [hoff i j hij, Matrix.one_apply_ne hij]


/-- Inversion leaves the integral of a continuous function unchanged under
the normalized Haar law at one level. The argument integrates
`f (x⁻¹ * y)` in the two orders. -/
theorem levelMixerHaar_integral_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (d : ℕ) (f : LevelMixer d → E) (hf : Continuous f) :
    (∫ u, f u⁻¹ ∂levelMixerHaar d) = ∫ u, f u ∂levelMixerHaar d := by
  let ν := levelMixerHaar d
  change (∫ u, f u⁻¹ ∂ν) = ∫ u, f u ∂ν
  let g (z : LevelMixer d × LevelMixer d) := f (z.1⁻¹ * z.2)
  have hc : Continuous g := hf.comp (continuous_fst.inv.mul continuous_snd)
  have hg : Integrable g (ν.prod ν) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hleft (x : LevelMixer d) : (∫ y, g (x, y) ∂ν) = ∫ y, f y ∂ν :=
    integral_mul_left_eq_self f x⁻¹
  have hright (y : LevelMixer d) : (∫ x, g (x, y) ∂ν) = ∫ x, f x⁻¹ ∂ν := by
    have h := integral_mul_left_eq_self (μ := ν) (fun x => f x⁻¹) y⁻¹
    simpa only [g, Prod.fst, Prod.snd, mul_inv_rev, inv_inv] using h
  calc
    _ = ∫ y, ∫ x, g (x, y) ∂ν ∂ν := by
      simp only [hright, integral_const, probReal_univ, one_smul]
    _ = ∫ z, g z ∂ν.prod ν := (integral_prod_symm g hg).symm
    _ = ∫ x, ∫ y, g (x, y) ∂ν ∂ν := integral_prod g hg
    _ = _ := by simp only [hleft, integral_const, probReal_univ, one_smul]

/-- The one-copy effect formula in the input conjugation convention
`U* F U` of the walk. -/
theorem levelMixerHaar_average_effect (F : MixerMatrix (d := d)) :
    (∫ u : LevelMixer d, u.valᴴ * F * u.val ∂levelMixerHaar d) =
      (Matrix.trace F / (d : ℂ)) • (1 : MixerMatrix (d := d)) := by
  have h := levelMixerHaar_integral_inv d (fun u => u.val * F * u.valᴴ)
    (mixerConjugation_continuous F)
  exact (by
    simpa only [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose] using h :
    (∫ u : LevelMixer d, u.valᴴ * F * u.val ∂levelMixerHaar d) =
      ∫ u : LevelMixer d, u.val * F * u.valᴴ ∂levelMixerHaar d).trans
      (levelMixerHaar_average_conjugation F)

end FirstMoment



section FailureBounds

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a nonnegative test (in particular a purity test or a squared discrepancy),
the first moment pays for a separate strict failure threshold. -/
theorem mixerTestFailure_le_of_integral [IsFiniteMeasure μ]
    {test : Ω → ℝ} (htest : 0 ≤ᵐ[μ] test) (hint : Integrable test μ)
    {threshold budget : ℝ} (hthreshold : 0 < threshold)
    (hbudget : ∫ z, test z ∂μ ≤ budget) :
    μ {z | threshold ≤ test z} ≤ ENNReal.ofReal (budget / threshold) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hthreshold).2
  simpa only [measureReal_def, mul_comm] using
    (mul_meas_ge_le_integral_of_nonneg htest hint threshold).trans hbudget

/-- Bias from the prescribed numerical target consumes part of the threshold.
This compares the actual real test directly with that target. -/
theorem mixerTestFailure_le_of_variance [IsFiniteMeasure μ]
    {test : Ω → ℝ} (htest : MemLp test 2 μ) {target bias threshold budget : ℝ}
    (hbias : |(∫ z, test z ∂μ) - target| ≤ bias)
    (hthreshold : bias < threshold) (hvariance : variance test μ ≤ budget) :
    μ {z | threshold ≤ |test z - target|} ≤
      ENNReal.ofReal (budget / (threshold - bias) ^ 2) := by
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq htest
    (sub_pos.mpr hthreshold)).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro z hz
    change threshold ≤ |test z - target| at hz
    change threshold - bias ≤ |test z - ∫ x, test x ∂μ|
    have hadd := abs_add_le (test z - ∫ x, test x ∂μ) ((∫ x, test x ∂μ) - target)
    rw [sub_add_sub_cancel] at hadd
    linarith
  · exact div_le_div_of_nonneg_right hvariance (sq_nonneg _)

/-- The scalar Lipschitz variance bound from the product mixer law gives the
dimension-explicit Chebyshev budget. The bias accounts for the numerical
comparison independently of the variance. -/
theorem mixerScalarFailure_le [IsFiniteMeasure μ]
    {test : Ω → ℝ} (htest : MemLp test 2 μ) (n : ℕ) (operatorNorm : ℝ)
    {dimension target bias threshold : ℝ} (hbias : |(∫ z, test z ∂μ) - target| ≤ bias)
    (hthreshold : bias < threshold)
    (hvariance : variance test μ ≤ 2 * (2 * n * operatorNorm) ^ 2 / dimension) :
    μ {z | threshold ≤ |test z - target|} ≤
      ENNReal.ofReal (8 * n ^ 2 * operatorNorm ^ 2 / dimension / (threshold - bias) ^ 2) := by
  convert mixerTestFailure_le_of_variance htest hbias hthreshold hvariance using 2
  ring

/-- Apply the exact product Haar variance premise to a prescribed scalar
test, with rate `8 n² B² / floor` and explicit allowance for bias. -/
theorem mixerTupleScalarFailure_le {Level : Type*} [Fintype Level] {dimension : Level → ℕ}
    {floor target bias threshold : ℝ} (hgap : MixerTupleVarianceBound dimension floor)
    {test : MixerTuple dimension → ℝ} (htest : MemLp test 2 (mixerTupleHaar dimension))
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hlip : ∀ u v, |test u - test v| ≤ (2 * n * B) * mixerTupleDistance u v)
    (hbias : |(∫ z, test z ∂mixerTupleHaar dimension) - target| ≤ bias)
    (hthreshold : bias < threshold) :
    mixerTupleHaar dimension {z | threshold ≤ |test z - target|} ≤
      ENNReal.ofReal (8 * n ^ 2 * B ^ 2 / floor / (threshold - bias) ^ 2) :=
  mixerScalarFailure_le htest n B hbias hthreshold
    (hgap test (2 * n * B) (by positivity) htest hlip)

/-- Failure of a purity or other nonnegative test, relative to the first
moment upper bound, is at most the inverse Markov multiplier. -/
theorem mixerPurityFailure_le [IsFiniteMeasure μ]
    {test : Ω → ℝ} (htest : 0 ≤ᵐ[μ] test) (hint : Integrable test μ)
    {bound multiplier : ℝ} (hbound : 0 < bound) (hmultiplier : 0 < multiplier)
    (hbudget : ∫ z, test z ∂μ ≤ bound) :
    μ {z | multiplier * bound ≤ test z} ≤ ENNReal.ofReal (1 / multiplier) := by
  refine (mixerTestFailure_le_of_integral htest hint (mul_pos hmultiplier hbound) hbudget).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm multiplier, div_mul_eq_div_div, div_self hbound.ne']

/-- The one-step absolute discrepancy satisfies the dimension estimate when
the second moment of each word, including the zero word when retained,
is bounded by its numerical probability times `2 / dimension`. -/
theorem mixerWordDiscrepancy_secondMoment_le (words : Finset I)
    (actual : I → Ω → ℝ) (p : I → ℝ) {dimension : ℝ} (hd : 0 < dimension)
    (hmass : ∑ j ∈ words, p j ≤ 1)
    (hint : ∀ j ∈ words, Integrable (fun z => (actual j z - p j) ^ 2) μ)
    (hword : ∀ j ∈ words, (∫ z, (actual j z - p j) ^ 2 ∂μ) ≤ 2 * p j / dimension)
    (herror : Integrable (fun z => (∑ j ∈ words, |actual j z - p j|) ^ 2) μ) :
    (∫ z, (∑ j ∈ words, |actual j z - p j|) ^ 2 ∂μ) ≤ 2 * words.card / dimension := by
  calc
    _ ≤ ∫ z, (words.card : ℝ) * ∑ j ∈ words, (actual j z - p j) ^ 2 ∂μ :=
      integral_mono herror ((integrable_finsetSum words hint).const_mul _) fun z => by
        simpa only [sq_abs] using
          (sq_sum_le_card_mul_sum_sq (s := words) (f := fun j => |actual j z - p j|))
    _ ≤ (words.card : ℝ) * ∑ j ∈ words, 2 * p j / dimension := by
      rw [integral_const_mul, integral_finsetSum words hint]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hword) (Nat.cast_nonneg _)
    _ = (words.card : ℝ) * ((2 / dimension) * ∑ j ∈ words, p j) := by
      apply congrArg ((words.card : ℝ) * ·)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2 / dimension)
      have hc := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) words.card)
      refine hc.trans_eq ?_
      ring

/-- Jensen's square bound for substochastic prefix weights. Missing incoming
mass is given zero discrepancy, as in the strict-path truncation. -/
theorem mixerWeightedDiscrepancy_sq_le (prefixes : Finset I) (weight error : I → ℝ)
    (hw : ∀ j ∈ prefixes, 0 ≤ weight j) (hmass : ∑ j ∈ prefixes, weight j ≤ 1) :
    (∑ j ∈ prefixes, weight j * error j) ^ 2 ≤
      ∑ j ∈ prefixes, weight j * error j ^ 2 := by
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul prefixes
    (g := fun j => weight j * error j ^ 2) hw
    (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _)) (fun j _ => ?_)).trans ?_
  · rw [mul_pow, pow_two (weight j), mul_assoc]
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass
      (Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))

/-- The second-moment cost of telescoping over a finite number of strict
depths, once each weighted prefix charge has its one-step bound. -/
theorem mixerPathDiscrepancy_secondMoment_le (depths : Finset I)
    (discrepancy : Ω → ℝ) (charge : I → Ω → ℝ) (B dimension : ℝ)
    (htele : ∀ z, |discrepancy z| ≤ ∑ j ∈ depths, charge j z)
    (hint : ∀ j ∈ depths, Integrable (fun z => (charge j z) ^ 2) μ)
    (hcharge : ∀ j ∈ depths, (∫ z, (charge j z) ^ 2 ∂μ) ≤ 2 * B / dimension)
    (herror : Integrable (fun z => (discrepancy z) ^ 2) μ) :
    (∫ z, (discrepancy z) ^ 2 ∂μ) ≤ (depths.card : ℝ) ^ 2 * (2 * B / dimension) := by
  calc
    _ ≤ ∫ z, (depths.card : ℝ) * ∑ j ∈ depths, (charge j z) ^ 2 ∂μ :=
      integral_mono herror ((integrable_finsetSum depths hint).const_mul _) fun z => by
        have hs := sq_sum_le_card_mul_sum_sq (s := depths) (f := fun j => charge j z)
        exact (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (htele z) 2 :
          discrepancy z ^ 2 ≤ _).trans hs
    _ ≤ (depths.card : ℝ) * ∑ j ∈ depths, 2 * B / dimension := by
      rw [integral_const_mul, integral_finsetSum depths hint]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcharge) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]

end FailureBounds

/-- Conditional integration of a weighted one-step discrepancy. The incoming
weight is a function of the higher draws, while the squared error bound holds
uniformly after fixing those draws and integrating over the current level. -/
theorem mixerPrefixCharge_integral_le {Higher Current : Type*}
    [MeasurableSpace Higher] [MeasurableSpace Current]
    {μ : Measure Higher} {ν : Measure Current} [SFinite μ] [SFinite ν]
    (weight : Higher → ℝ) (error : Higher → Current → ℝ) (budget : ℝ)
    (hweight : ∀ x, 0 ≤ weight x) (hweightInt : Integrable weight μ)
    (hint : Integrable (fun z : Higher × Current => weight z.1 * (error z.1 z.2) ^ 2)
      (μ.prod ν))
    (hsection : ∀ x, (∫ y, (error x y) ^ 2 ∂ν) ≤ budget) :
    (∫ z : Higher × Current, weight z.1 * (error z.1 z.2) ^ 2 ∂μ.prod ν) ≤
      budget * ∫ x, weight x ∂μ := by
  rw [integral_prod _ hint, ← integral_const_mul]
  refine integral_mono hint.integral_prod_left (hweightInt.const_mul _) fun x => ?_
  change (∫ y, weight x * (error x y) ^ 2 ∂ν) ≤ budget * weight x
  rw [integral_const_mul, mul_comm budget]
  exact mul_le_mul_of_nonneg_left (hsection x) (hweight x)

/-- Telescoping through one strict level of the finite prefix tree uses
actual incoming weights and substochastic numerical suffixes. -/
theorem mixerPrefixDiscrepancy_succ {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    (parent : Q → P) (actual numerical : P → ℝ) (a p : Q → ℝ)
    (hactual : ∀ x, 0 ≤ actual x) (hp : ∀ y, 0 ≤ p y)
    (hmass : ∀ x, ∑ y ∈ Finset.univ.filter (fun y => parent y = x), p y ≤ 1) :
    (∑ y, |actual (parent y) * a y - numerical (parent y) * p y|) ≤
      (∑ y, actual (parent y) * |a y - p y|) + ∑ x, |actual x - numerical x| := by
  classical
  have hsplit (y : Q) :
      actual (parent y) * a y - numerical (parent y) * p y =
        actual (parent y) * (a y - p y) +
          (actual (parent y) - numerical (parent y)) * p y := by ring
  calc
    _ ≤ ∑ y, (actual (parent y) * |a y - p y| +
        |actual (parent y) - numerical (parent y)| * p y) := by
      apply Finset.sum_le_sum
      intro y _
      rw [hsplit]
      simpa only [abs_mul, abs_of_nonneg (hactual (parent y)), abs_of_nonneg (hp y)] using
        abs_add_le (actual (parent y) * (a y - p y))
          ((actual (parent y) - numerical (parent y)) * p y)
    _ = (∑ y, actual (parent y) * |a y - p y|) +
        ∑ y, |actual (parent y) - numerical (parent y)| * p y := Finset.sum_add_distrib
    _ ≤ _ := by
      apply add_le_add_right
      rw [← Finset.sum_fiberwise Finset.univ parent]
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        _ = |actual x - numerical x| * ∑ y ∈ Finset.univ.filter (fun y => parent y = x), p y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [(Finset.mem_filter.mp hy).2]
        _ ≤ _ := by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hmass x) (abs_nonneg (actual x - numerical x))

/-- The two coefficients in the one-level twirl of the squared effect.
The scalar moment hypotheses hold for a positive contraction with first
and second normalized traces `p` and `f`. -/
theorem mixerTwoCopyCoefficient_bounds {d p f : ℝ}
    (hd : 2 ≤ d) (hp : 0 ≤ p) (hvariance : p ^ 2 ≤ f) (hcontract : f ≤ p)
    (htrace : f ≤ d * p ^ 2) :
    let a := (d ^ 2 * p ^ 2 - f) / (d ^ 2 - 1)
    let b := d * (f - p ^ 2) / (d ^ 2 - 1)
    0 ≤ a ∧ a ≤ p ^ 2 ∧ 0 ≤ b ∧ b ≤ 2 * p / d := by
  have hdpos : 0 < d := by linarith
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hden : 0 < d ^ 2 - 1 := by nlinarith
  dsimp only
  refine ⟨?_, ?_, div_nonneg (mul_nonneg hdpos.le (sub_nonneg.mpr hvariance)) hden.le, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr
      (htrace.trans (mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)))) hden.le
  · apply (div_le_iff₀ hden).2
    nlinarith only [hvariance]
  · have hsub : f - p ^ 2 ≤ p := by linarith [sq_nonneg p]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub hdpos.le) hden.le).trans ?_
    apply (div_le_div_iff₀ hden hdpos).2
    have hcalc : d ^ 2 ≤ 2 * (d ^ 2 - 1) := by linarith
    calc
      d * p * d = p * d ^ 2 := by ring
      _ ≤ p * (2 * (d ^ 2 - 1)) := mul_le_mul_of_nonneg_left hcalc hp
      _ = _ := by ring

/-- Apply the first and two-copy moments of a single effect to its
centered word probability. The retained density may be mixed. -/
theorem mixerWordSecondMoment_le_of_twirl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {test : Ω → ℝ} {d p f purity : ℝ}
    (htest : MemLp test 2 μ) (hd : 2 ≤ d) (hp : 0 ≤ p)
    (hvariance : p ^ 2 ≤ f) (hcontract : f ≤ p) (htrace : f ≤ d * p ^ 2)
    (hpurity : purity ≤ 1) (hmean : (∫ z, test z ∂μ) = p)
    (hraw : (∫ z, test z ^ 2 ∂μ) ≤
      (d ^ 2 * p ^ 2 - f) / (d ^ 2 - 1) + d * (f - p ^ 2) / (d ^ 2 - 1) * purity) :
    (∫ z, (test z - p) ^ 2 ∂μ) ≤ 2 * p / d := by
  obtain ⟨_, ha, hb, hb'⟩ := mixerTwoCopyCoefficient_bounds hd hp hvariance hcontract htrace
  rw [← hmean, ← variance_eq_integral htest.aemeasurable, variance_eq_sub htest, hmean]
  have hprod := mul_le_mul_of_nonneg_left hpurity hb
  rw [mul_one] at hprod
  change (∫ z, test z ^ 2 ∂μ) - p ^ 2 ≤ 2 * p / d
  linarith

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The norm of each column stays bounded by one under a sequence of
contractions, including on branches shortened at a terminating contact. -/
theorem mixerIterate_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (step : ℕ → E →L[ℂ] E) (hstep : ∀ j, ‖step j‖ ≤ 1) (column : ℕ → E)
    (hcolumn : ∀ j, column (j + 1) = step j (column j)) (hstart : ‖column 0‖ ≤ 1)
    (n : ℕ) : ‖column n‖ ≤ 1 := by
  induction n with
  | zero => exact hstart
  | succ n ih =>
    rw [hcolumn]
    exact ((step n).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hstep n)
      (norm_nonneg _)).trans (by simpa only [one_mul] using ih))

/-- Discrete telescoping on normalized columns. At each date the two
contractions can read the same mixer again. -/
theorem mixerIterate_dist_le (left right : ℕ → E →L[ℂ] E)
    (hleft : ∀ j, ‖left j‖ ≤ 1) (hright : ∀ j, ‖right j‖ ≤ 1)
    (δ : ℝ) (hstep : ∀ j, ‖left j - right j‖ ≤ δ)
    (u v : ℕ → E) (hu : ∀ j, u (j + 1) = left j (u j))
    (hv : ∀ j, v (j + 1) = right j (v j)) (hstart : u 0 = v 0) (hnorm : ‖u 0‖ ≤ 1)
    (n : ℕ) : ‖u n - v n‖ ≤ n * δ := by
  have hstart' : ‖v 0‖ ≤ 1 := hstart ▸ hnorm
  have hnormalized := mixerIterate_norm_le right hright v hv hstart'
  induction n with
  | zero => simp [hstart]
  | succ n ih =>
    rw [hu, hv, Nat.cast_succ, add_mul, one_mul]
    rw [show left n (u n) - right n (v n) =
      left n (u n - v n) + (left n - right n) (v n) by
        rw [map_sub, _root_.sub_apply]
        abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((left n).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hleft n)
        (norm_nonneg _)).trans (by simpa only [one_mul] using ih))
    · refine ((left n - right n).le_opNorm _).trans ?_
      exact ((mul_le_mul_of_nonneg_left (hnormalized n) (norm_nonneg _)).trans
        (by simpa only [mul_one] using hstep n))

end Evolution

section ScalarTests

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On unnormalized columns of norm at most one, the quadratic real
reading has Lipschitz coefficient twice the test operator norm. -/
theorem mixerQuadraticTest_difference_le (B : E →L[ℂ] E) (u v : E)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |(⟪u, B u⟫_ℂ).re - (⟪v, B v⟫_ℂ).re| ≤ 2 * ‖B‖ * ‖u - v‖ := by
  have h (x y : E) : ‖⟪x, B y⟫_ℂ‖ ≤ ‖x‖ * (‖B‖ * ‖y‖) :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
  have hsum : ⟪u, B u⟫_ℂ - ⟪v, B v⟫_ℂ =
      ⟪u - v, B u⟫_ℂ + ⟪v, B (u - v)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    abel
  rw [← Complex.sub_re, hsum]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  apply (add_le_add (h _ _) (h _ _)).trans
  have hu' := mul_le_mul_of_nonneg_left hu (norm_nonneg B)
  have hv' := mul_le_mul_of_nonneg_right hv
    (mul_nonneg (norm_nonneg B) (norm_nonneg (u - v)))
  have hfirst := mul_le_mul_of_nonneg_left hu' (norm_nonneg (u - v))
  trans ‖u - v‖ * (‖B‖ * 1) + 1 * (‖B‖ * ‖u - v‖)
  · exact add_le_add hfirst hv'
  · exact le_of_eq (by ring)

/-- The real scalar readings of contractive iterations have the Lipschitz
constant needed for the product Haar test. The matrix tuple is held fixed
throughout each of the two iterations. -/
theorem mixerOrbitTest_difference_le {Level : Type*} [Fintype Level] {dimension : Level → ℕ}
    (step : MixerTuple dimension → ℕ → E →L[ℂ] E)
    (hcontract : ∀ z j, ‖step z j‖ ≤ 1)
    (hstep : ∀ (u v : MixerTuple dimension) j,
      ‖step u j - step v j‖ ≤ mixerTupleDistance u v)
    (column : MixerTuple dimension → ℕ → E)
    (hcolumn : ∀ z j, column z (j + 1) = step z j (column z j))
    (hstart : ∀ u v, column u 0 = column v 0) (hnorm : ∀ z, ‖column z 0‖ ≤ 1)
    (B : E →L[ℂ] E) (n : ℕ) (u v : MixerTuple dimension) :
    |(⟪column u n, B (column u n)⟫_ℂ).re - (⟪column v n, B (column v n)⟫_ℂ).re| ≤
      (2 * n * ‖B‖) * mixerTupleDistance u v := by
  have hu := mixerIterate_norm_le (step u) (hcontract u) (column u) (hcolumn u) (hnorm u) n
  have hv := mixerIterate_norm_le (step v) (hcontract v) (column v) (hcolumn v) (hnorm v) n
  refine (mixerQuadraticTest_difference_le B _ _ hu hv).trans ?_
  have hdist := mixerIterate_dist_le (step u) (step v) (hcontract u) (hcontract v)
    (mixerTupleDistance u v) (hstep u v) (column u) (column v) (hcolumn u) (hcolumn v)
    (hstart u v) (hnorm u) n
  exact (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * ‖B‖)).trans_eq (by ring)

end ScalarTests

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- A weighted summable series transfers the integer bounds on the retained
window and pays the full envelope on the omitted indices. The term can
already include the tensor with the doubled interpolation coefficient. -/
theorem mixerInterpolation_norm_le {J : Type*} (window : Finset J) (term : J → E)
    (weight : J → ℝ) (hweight : Summable weight) (hpos : ∀ j, 0 ≤ weight j)
    {retained omitted : ℝ} (hretained : ∀ j ∈ window, ‖term j‖ ≤ retained * weight j)
    (homitted : ∀ j ∉ window, ‖term j‖ ≤ omitted * weight j) :
    ‖∑' j, term j‖ ≤ retained * (∑ j ∈ window, weight j) +
      omitted * ∑' j : {j : J // j ∉ window}, weight j.val := by
  classical
  have hfull (j : J) : ‖term j‖ ≤ max retained omitted * weight j := by
    by_cases hj : j ∈ window
    · exact (hretained j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos j))
    · exact (homitted j hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpos j))
  have hnorm : Summable (fun j => ‖term j‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg (term j)) hfull (hweight.mul_left _)
  rw [← hnorm.of_norm.sum_add_tsum_subtype_compl window]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hretained)
  · have hnormtail : Summable (fun j : {j : J // j ∉ window} => ‖term j.val‖) :=
      hnorm.subtype _
    have hweighttail : Summable (fun j : {j : J // j ∉ window} => omitted * weight j.val) :=
      (hweight.mul_left omitted).subtype _
    apply (norm_tsum_le_tsum_norm hnormtail).trans
    rw [← tsum_mul_left]
    exact hnormtail.tsum_mono hweighttail (fun j => homitted j.val j.property)

/-- A polynomially weighted Fourier norm controls the coefficient tail
outside any window containing the indicated bounded integer frequencies. -/
theorem mixerInterpolation_tail_le (window : Finset ℤ) (weight : ℤ → ℝ)
    (hweight : Summable weight) (hpos : ∀ q, 0 ≤ weight q)
    {radius : ℝ} (hradius : 0 < radius) (order : ℕ)
    (hwindow : ∀ q ∉ window, radius ≤ 1 + (q.natAbs : ℝ))
    (hweighted : Summable (fun q => (1 + (q.natAbs : ℝ)) ^ order * weight q)) :
    (∑' q : {q : ℤ // q ∉ window}, weight q.val) ≤
      (∑' q : ℤ, (1 + (q.natAbs : ℝ)) ^ order * weight q) / radius ^ order := by
  have hpow : 0 < radius ^ order := pow_pos hradius _
  have hs : (∑' q : {q : ℤ // q ∉ window}, weight q.val) ≤
      ∑' q : {q : ℤ // q ∉ window},
        ((1 + (q.val.natAbs : ℝ)) ^ order * weight q.val) / radius ^ order := by
    have hw := hweight.subtype {q | q ∉ window}
    have hW := (hweighted.div_const (radius ^ order)).subtype {q | q ∉ window}
    refine hw.tsum_mono hW (fun q => (le_div_iff₀ hpow).2 ?_)
    change weight q.val * radius ^ order ≤ _
    rw [mul_comm (weight q.val)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hradius.le (hwindow q.val q.property) order) (hpos q.val)
  refine hs.trans ?_
  rw [tsum_div_const]
  apply div_le_div_of_nonneg_right _ hpow.le
  exact hweighted.tsum_subtype_le _ {q | q ∉ window} (fun q =>
    mul_nonneg (pow_nonneg (by positivity) _) (hpos q))

end Interpolation

section ClockMenu

variable {Level : Type*} [Fintype Level] {dimension : Level → ℕ}
variable {frame : Measure ScalarModel.Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → ScalarModel.Hilbert}

/-- Clock tests keep both unnormalized terminal columns. Their squared
discrepancy is Lipschitz whenever both of these columns are. -/
theorem mixerClockLoss_difference_le (clock : QG.Scalar.Evaporation.ClockTests (MixerTuple dimension) frame fibre)
    (j : QG.Scalar.Evaporation.ClockTest) {K A B : ℝ}
    (hbound : ∀ z, ‖clock.actual j z - clock.ideal j z‖ ≤ K)
    (hactual : ∀ u v,
      ‖clock.actual j u - clock.actual j v‖ ≤ A * mixerTupleDistance u v)
    (hideal : ∀ u v,
      ‖clock.ideal j u - clock.ideal j v‖ ≤ B * mixerTupleDistance u v)
    (u v : MixerTuple dimension) :
    |clock.loss j u - clock.loss j v| ≤ (2 * K * (A + B)) * mixerTupleDistance u v :=
  (clock.loss_variation j u v (hbound u) (hbound v) (hactual u v) (hideal u v)).trans_eq
    (by ring)

/-- The scalar and squared clock budgets pay for the prescribed finite menu on the same
product Haar draw at one dyad. -/
theorem mixerTestMenu_dyad_good (P : ScalarModel.RecordTape.Tape) (G : QG.Scalar.Evaporation.Grid)
    (error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → MixerTuple dimension → ℝ)
    (tolerance : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (herror : ∀ j p, Measurable (error j p))
    (clock : QG.Scalar.Evaporation.GridPoint P G → QG.Scalar.Evaporation.ClockTests (MixerTuple dimension) frame fibre)
    (clockTolerance : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hr' : r ≠ ∞) (b k : ℕ)
    (hmesh : ∀ w ∈ G.widths P, (w : ℝ≥0∞) ≤ r ^ b)
    (hscalar : ∀ j p, mixerTupleHaar dimension {z | tolerance j p < error j p z} ≤
      QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k)
    (hclockTolerance : ∀ j p, 0 < clockTolerance j p)
    (hclock : ∀ j p,
      (∫⁻ z, ENNReal.ofReal ((clock p).loss j z) ∂mixerTupleHaar dimension) ≤
        ENNReal.ofReal ((clockTolerance j p) ^ 2) *
          QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k) :
    let M := QG.Scalar.Evaporation.testMenu P G error tolerance herror clock clockTolerance
    1 - (r ^ (k + 2))⁻¹ ≤ mixerTupleHaar dimension M.good ∧ M.good.Nonempty := by
  let M := QG.Scalar.Evaporation.testMenu P G error tolerance herror clock clockTolerance
  have hr1 : (1 : ℝ≥0∞) < r := (by norm_num : (1 : ℝ≥0∞) < 2).trans_le hr
  refine M.dyad_good (mixerTupleHaar dimension) r hr1 hr' _ k
    (QG.Scalar.Evaporation.card_gridQuery_le P G r hr b hmesh) ?_
  rintro ⟨j | j, p⟩
  · exact hscalar j p
  · have hδ : ENNReal.ofReal ((clockTolerance j p) ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hclockTolerance j p))).ne'
    exact (ENNReal.mul_le_mul_iff_right hδ ENNReal.ofReal_ne_top).1
      (((clock p).mul_measure_bad_le (mixerTupleHaar dimension) j _).trans (hclock j p))

end ClockMenu

end QG.Scalar.Microscopic
