import QG.Scalar.Fields.Occupation.ScalarConversion
import QG.Scalar.Fields.Reconstruction.WaveFourierCut
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction

/-! The stage-limited scalar conversion on the paired one- and three-scalar
Lebesgue spaces. All cutoffs are on the original physical frequencies. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter QG.ScalarModel QG.ScalarModel.BH NormedSpace
open scoped Classical ContDiff ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields.ScalarConversion

set_option maxHeartbeats 1000000

open private four_le_annulusLower lowUpper_le total_quasiPreserving from QG.Scalar.Fields.Occupation.ScalarConversion

/-- One permitted smooth cutoff for the prescribed plateau and stop. -/
def stageTaper (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

theorem stageTaper_smooth : ContDiff ℝ ∞ stageTaper :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem stageTaper_range (s : ℝ) : stageTaper s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem stageTaper_plateau {s : ℝ} (hs : s ≤ 1) : stageTaper s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stageTaper_stop {s : ℝ} (hs : 2 ≤ s) : stageTaper s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

def stageScale (B : ℝ) : ℝ := Real.log (2 + B) ^ (4 / 5 : ℝ)

def stageWeight (B : ℝ) (j : ℕ) : ℝ := stageTaper ((2 : ℝ)^j / stageScale B)

theorem stageWeight_plateau {B : ℝ} (hB : 0 ≤ B) {j : ℕ} (hj : (2 : ℝ)^j ≤ stageScale B) :
    stageWeight B j = 1 :=
  stageTaper_plateau ((div_le_one (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)).mpr hj)

/-- A finite prefix containing every nonzero staged label. -/
def stageLabels (B : ℝ) : Finset ℕ :=
  Finset.range ⌈2 * stageScale B⌉₊

theorem stageWeight_zero_outside {B : ℝ} (hB : 0 ≤ B) {j : ℕ} (hj : j ∉ stageLabels B) :
    stageWeight B j = 0 := by
  have hs : 0 < stageScale B := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hJ : ⌈2 * stageScale B⌉₊ ≤ j := by
    simpa only [stageLabels, Finset.mem_range, not_lt] using hj
  have hpow : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast j.lt_two_pow_self.le
  exact stageTaper_stop ((le_div_iff₀ hs).mpr
    ((Nat.le_ceil _).trans ((Nat.cast_le.mpr hJ).trans hpow)))

/-- Intersection of the incident dyad with the original active frequency floor. -/
def stageBand (c : Constants) (a B : ℝ) (j : ℕ) : Set Space3 :=
  lowBand a j ∩ {p | B ^ (-(1 / 8) : ℝ) ≤ frequency c p}

theorem stageBand_measurable (c : Constants) (a B : ℝ) (j : ℕ) :
    MeasurableSet (stageBand c a B j) :=
  (lowBand_measurable a j).inter (measurableSet_le measurable_const
    (measurable_const.mul continuous_norm.measurable))

theorem outgoing_floor_of_incident {c : Constants} {a B : ℝ} (ha : 0 < a) {j : ℕ}
    {p k : Space3} (hp : p ∈ stageBand c a B j) (hk : k ∈ annulus a j) :
    B ^ (-(1 / 8) : ℝ) ≤ frequency c k := by
  have hlen : 0 ≤ c.length := Real.sqrt_nonneg _
  have hLow := (hp.1.2).trans_le (lowUpper_le ha j)
  have hHigh := (four_le_annulusLower ha j).trans_lt hk.1
  exact hp.2.trans (mul_le_mul_of_nonneg_left (by linarith only [hLow, hHigh, ha]) hlen)

private def stageSymbol (c : Constants) (a B : ℝ) (j : ℕ) : Space3 → ℂ :=
  (stageBand c a B j).indicator (fun _ => 1)

private theorem stageSymbol_measurable (c : Constants) (a B : ℝ) (j : ℕ) :
    Measurable (stageSymbol c a B j) :=
  measurable_const.indicator (stageBand_measurable c a B j)

private theorem stageSymbol_bound (c : Constants) (a B : ℝ) (j : ℕ) (p : Space3) :
    ‖stageSymbol c a B j p‖ ≤ 1 := by
  by_cases hp : p ∈ stageBand c a B j <;> simp [stageSymbol, hp]

def stageSource (c : Constants) (a B : ℝ) (j : ℕ) : MomentumL2 →L[ℂ] MomentumL2 :=
  waveL2Multiplier (stageSymbol_measurable c a B j) (stageSymbol_bound c a B j)

theorem stageSource_ae (c : Constants) (a B : ℝ) (j : ℕ) (η : MomentumL2) :
    stageSource c a B j η =ᵐ[(volume : Measure Space3)] (stageBand c a B j).indicator η := by
  filter_upwards [waveL2Multiplier_ae (stageSymbol_measurable c a B j)
    (stageSymbol_bound c a B j) η] with p hp
  change stageSource c a B j η p = _ at hp
  rw [hp]
  by_cases h : p ∈ stageBand c a B j <;> simp [stageSymbol, h]

theorem stageSource_inner (c : Constants) (a B : ℝ) (j : ℕ) (η ξ : MomentumL2) :
    ⟪stageSource c a B j η, ξ⟫_ℂ = ⟪η, stageSource c a B j ξ⟫_ℂ :=
  waveL2Multiplier_inner (stageSymbol_measurable c a B j) (stageSymbol_bound c a B j)
    (by intro p; by_cases hp : p ∈ stageBand c a B j <;> simp [stageSymbol, hp]) η ξ

theorem stageSource_idempotent (c : Constants) (a B : ℝ) (j : ℕ) (η : MomentumL2) :
    stageSource c a B j (stageSource c a B j η) = stageSource c a B j η := by
  apply Lp.ext
  filter_upwards [stageSource_ae c a B j (stageSource c a B j η),
    stageSource_ae c a B j η] with p hp hη
  by_cases h : p ∈ stageBand c a B j <;> simp [hp, hη, h]

private theorem stageSource_mem (c : Constants) (a B : ℝ) (j : ℕ) (η : MomentumL2) :
    stageSource c a B j η ∈ lowSpace a j := by
  change ∀ᵐ p ∂(volume : Measure Space3), p ∉ lowBand a j → stageSource c a B j η p = 0
  filter_upwards [stageSource_ae c a B j η] with p hp h
  rw [hp, Set.indicator_of_notMem (fun he => h he.1)]

private def stageIntoLowSpace (c : Constants) (a B : ℝ) (j : ℕ) :
    MomentumL2 →L[ℂ] lowSpace a j :=
  (stageSource c a B j).codRestrict (lowSpace a j) (stageSource_mem c a B j)

/-- The partial isometry for a scalar conversion with its incident floor.
The daughter floor follows from the annular support. -/
def stageDyad (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) (j : ℕ) :
    MomentumL2 →L[ℂ] ThreeScalarL2 :=
  (isometry ha j).toContinuousLinearMap.comp (stageIntoLowSpace c a B j)

theorem stageDyad_read (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) (j : ℕ) (η : MomentumL2) :
    stageDyad c ha B j η =ᵐ[(volume : Measure (Shell 3))]
      wave a j ((stageBand c a B j).indicator η) := by
  have h := total_quasiPreserving.ae (stageSource_ae c a B j η)
  have he := isometry_apply_ae ha (stageIntoLowSpace c a B j η)
  filter_upwards [he, h] with k hk hp
  rw [show stageDyad c ha B j η k = _ from hk, wave_formula, wave_formula]
  exact congrArg (fun z : ℂ => z * _) hp

theorem stageDyad_support (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) (j : ℕ) (η : MomentumL2) :
    ∀ᵐ k ∂(volume : Measure (Shell 3)), stageDyad c ha B j η k ≠ 0 →
      total k ∈ stageBand c a B j ∧
        ∀ i, k i ∈ annulus a j ∧ B ^ (-(1 / 8) : ℝ) ≤ frequency c (k i) := by
  filter_upwards [stageDyad_read c ha B j η] with k hk h
  have h' := wave_support ha (hk ▸ h)
  have hp : total k ∈ stageBand c a B j := by
    by_contra hn
    exact h'.1 (indicator_of_notMem hn _)
  exact ⟨hp, fun i => ⟨h'.2 i, outgoing_floor_of_incident ha hp (h'.2 i)⟩⟩

theorem stageDyad_adjoint_self (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) (j : ℕ)
    (η : MomentumL2) :
    (stageDyad c ha B j).adjoint (stageDyad c ha B j η) = stageSource c a B j η := by
  apply ext_inner_left ℂ
  intro ξ
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪isometry ha j (stageIntoLowSpace c a B j ξ),
      isometry ha j (stageIntoLowSpace c a B j η)⟫_ℂ = _
  rw [LinearIsometry.inner_map_map]
  change ⟪stageSource c a B j ξ, stageSource c a B j η⟫_ℂ = _
  rw [stageSource_inner, stageSource_idempotent]

theorem stageDyad_adjoint_other (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) {i j : ℕ}
    (hij : i ≠ j) (η : MomentumL2) :
    (stageDyad c ha B i).adjoint (stageDyad c ha B j η) = 0 := by
  apply ext_inner_left ℂ
  intro ξ
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  exact isometry_label_orthogonal ha hij _ _

/-- The exact staged one-to-three block with a real coefficient on each dyad. -/
def stageTransfer (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    MomentumL2 →L[ℂ] ThreeScalarL2 :=
  ∑ j ∈ stageLabels B, stageWeight B j • stageDyad c ha B j

theorem stageTransfer_adjoint (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    (stageTransfer c ha B).adjoint =
      ∑ j ∈ stageLabels B, stageWeight B j • (stageDyad c ha B j).adjoint := by
  simp only [stageTransfer, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (((stageWeight B j : ℝ) : ℂ) • stageDyad c ha B j).adjoint =
    ((stageWeight B j : ℝ) : ℂ) • (stageDyad c ha B j).adjoint
  rw [map_smulₛₗ, Complex.conj_ofReal]


private theorem stageSource_cross_zero (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ)
    {i j : ℕ} (hij : i ≠ j) (η : MomentumL2) :
    stageSource c a B i (stageSource c a B j η) = 0 := by
  apply Lp.ext
  filter_upwards [stageSource_ae c a B i (stageSource c a B j η),
    stageSource_ae c a B j η, Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with p hp hq hz
  rw [hp, hz]
  by_cases h : p ∈ stageBand c a B i
  · have h' : p ∉ stageBand c a B j :=
      fun he => Set.disjoint_left.mp (lowBands_disjoint ha hij) h.1 he.1
    rw [indicator_of_mem h, hq, indicator_of_notMem h']
    rfl
  · exact indicator_of_notMem h _

theorem stageTransfer_onDyad (c : Constants) {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 0 ≤ B)
    (j : ℕ) (η : MomentumL2) :
    stageTransfer c ha B (stageSource c a B j η) = stageWeight B j • stageDyad c ha B j η := by
  have hSelf : stageDyad c ha B j (stageSource c a B j η) = stageDyad c ha B j η := by
    unfold stageDyad
    exact congrArg (isometry ha j) (Subtype.ext (stageSource_idempotent c a B j η))
  have hOther (i : ℕ) (hi : i ≠ j) : stageDyad c ha B i (stageSource c a B j η) = 0 := by
    have hz : stageIntoLowSpace c a B i (stageSource c a B j η) = 0 :=
      Subtype.ext (stageSource_cross_zero c ha B hi η)
    simp [stageDyad, hz]
  simp only [stageTransfer, _root_.sum_apply, _root_.smul_apply]
  rw [Finset.sum_eq_single j
    (fun i _ hi => by rw [hOther i hi, smul_zero])
    (fun h => by rw [stageWeight_zero_outside hB h, zero_smul])]
  rw [hSelf]

theorem stageTransfer_adjoint_onDyad (c : Constants) {a : ℝ} (ha : 0 < a) {B : ℝ}
    (hB : 0 ≤ B) (j : ℕ) (η : MomentumL2) :
    (stageTransfer c ha B).adjoint (stageDyad c ha B j η) =
      stageWeight B j • stageSource c a B j η := by
  simp only [stageTransfer_adjoint, _root_.sum_apply, _root_.smul_apply]
  rw [Finset.sum_eq_single j
    (fun i _ hi => by rw [stageDyad_adjoint_other c ha B hi, smul_zero])
    (fun h => by rw [stageWeight_zero_outside hB h, zero_smul])]
  rw [stageDyad_adjoint_self]

/-- Both particle sectors carry their Lebesgue norm in the Hilbert sum. -/
private theorem pairedL2_separable :
    TopologicalSpace.SeparableSpace (WithLp 2 (MomentumL2 × ThreeScalarL2)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite _
  let : IsSeparable (volume : Measure (Shell 3)) := isSeparable_of_sigmaFinite _
  let : SecondCountableTopology MomentumL2 := Lp.SecondCountableTopology
  let : SecondCountableTopology ThreeScalarL2 := Lp.SecondCountableTopology
  infer_instance

abbrev StageHilbert : Hilbert where
  E := WithLp 2 (MomentumL2 × ThreeScalarL2)
  separable := pairedL2_separable

private def injectThree : ThreeScalarL2 →L[ℂ] StageHilbert.E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ MomentumL2 ThreeScalarL2).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ MomentumL2 ThreeScalarL2)

/-- The forward map sends the one-scalar column into the three-scalar column. -/
def stageForward (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) : Op StageHilbert :=
  injectThree.comp ((stageTransfer c ha B).comp (WithLp.fstL 2 ℂ _ _))

theorem stageForward_apply (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ)
    (v : StageHilbert.E) :
    stageForward c ha B v = WithLp.toLp 2 (0, stageTransfer c ha B v.fst) := rfl

theorem stageForward_adjoint_apply (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ)
    (v : StageHilbert.E) :
    (stageForward c ha B).adjoint v =
      WithLp.toLp 2 ((stageTransfer c ha B).adjoint v.snd, 0) := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, stageForward_apply]
  simp only [WithLp.prod_inner_apply, inner_zero_left, inner_zero_right, add_zero, zero_add,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- The skew angular generator on the paired scalar sectors. -/
def stageSkew (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) : Op StageHilbert :=
  ((Real.pi / 2 : ℝ) : ℂ) • (stageForward c ha B - (stageForward c ha B).adjoint)

theorem stageSkew_star (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    star (stageSkew c ha B) = -stageSkew c ha B := by
  rw [stageSkew, star_smul, star_sub, Complex.star_def, Complex.conj_ofReal]
  change ((Real.pi / 2 : ℝ) : ℂ) •
    ((stageForward c ha B).adjoint - ((stageForward c ha B).adjoint).adjoint) = _
  rw [ContinuousLinearMap.adjoint_adjoint, ← smul_neg, neg_sub]

/-- The manuscript's self-adjoint Hamiltonian before the outer sandwich. -/
def stageHamiltonian (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) : Op StageHilbert :=
  (c.hbar : ℂ) • (Complex.I • stageSkew c ha B)

theorem stageHamiltonian_selfAdjoint (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    IsSelfAdjoint (stageHamiltonian c ha B) := by
  rw [IsSelfAdjoint, stageHamiltonian, star_smul, star_smul, stageSkew_star]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, smul_neg, neg_smul, neg_neg]

open QG.Scalar.Scattering.BoundedInteraction.Group (exponentialGroup exponentialGroup_apply)

local instance : NormedAlgebra ℚ (Op StageHilbert) := NormedAlgebra.restrictScalars ℚ ℂ _

private theorem positiveStoneGenerator_selfAdjoint (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    IsSelfAdjoint ((-Complex.I) • stageSkew c ha B) := by
  rw [IsSelfAdjoint, star_smul, stageSkew_star]
  simp only [star_neg, Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]

/-- The scalar one-to-three rotation and its reverse at arbitrary signed times. -/
def stageRotation (c : Constants) {a : ℝ} (ha : 0 < a) (B s : ℝ) :
    Unitary StageHilbert StageHilbert :=
  (exponentialGroup ((-Complex.I) • stageSkew c ha B)
    (positiveStoneGenerator_selfAdjoint c ha B)).U s

theorem stageRotation_apply (c : Constants) {a : ℝ} (ha : 0 < a) (B s : ℝ) (v : StageHilbert.E) :
    stageRotation c ha B s v = exp (s • stageSkew c ha B) v := by
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [stageRotation, exponentialGroup_apply, smul_smul, hI, one_smul]
  rfl

theorem stageRotation_symm (c : Constants) {a : ℝ} (ha : 0 < a) (B s : ℝ) :
    (stageRotation c ha B s).symm = stageRotation c ha B (-s) := by
  ext v
  apply (stageRotation c ha B s).injective
  rw [LinearIsometryEquiv.apply_symm_apply, stageRotation_apply, stageRotation_apply]
  symm
  rw [← mul_apply_eq_comp, ← exp_add_of_commute
    (((Commute.refl (stageSkew c ha B)).smul_left s).smul_right (-s)),
    ← add_smul, add_neg_cancel, zero_smul, exp_zero, one_apply_eq_self]

end QG.Scalar.Fields.ScalarConversion
