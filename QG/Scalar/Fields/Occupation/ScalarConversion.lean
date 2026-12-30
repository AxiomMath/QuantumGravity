import QG.Boson.Sectors
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSmooth
import Mathlib.MeasureTheory.Function.L2Space

/-! Volume I, scalar one-to-three conversion on a fixed momentum dyad. -/

noncomputable section

open MeasureTheory Set Filter QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped ContDiff Convolution InnerProductSpace

namespace QG.Scalar.Fields.ScalarConversion

set_option maxHeartbeats 800000

open private triangle triangle_norm triangle_sum from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

def lowLower (a : ℝ) (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (j + 1) * a

def lowUpper (a : ℝ) (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j * a

def lowBand (a : ℝ) (j : ℕ) : Set Space3 :=
  {p | lowLower a j < ‖p‖ ∧ ‖p‖ < lowUpper a j}

def closedLowBand (a : ℝ) (j : ℕ) : Set Space3 :=
  {p | lowLower a j ≤ ‖p‖ ∧ ‖p‖ ≤ lowUpper a j}

def annulusLower (a : ℝ) (j : ℕ) : ℝ := 5 * a - lowLower a j

def annulusWidth (a : ℝ) (j : ℕ) : ℝ :=
  a * (2 : ℝ)⁻¹ ^ (j + 4) * Real.exp (-(2 : ℝ) ^ (j + 1))

def annulusUpper (a : ℝ) (j : ℕ) : ℝ := annulusLower a j + annulusWidth a j

def annulus (a : ℝ) (j : ℕ) : Set Space3 :=
  {k | annulusLower a j < ‖k‖ ∧ ‖k‖ < annulusUpper a j}

private theorem dyad_le_one (j : ℕ) : (2 : ℝ)⁻¹ ^ j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem lowUpper_le {a : ℝ} (ha : 0 < a) (j : ℕ) : lowUpper a j ≤ a := by
  unfold lowUpper
  simpa using mul_le_mul_of_nonneg_right (dyad_le_one j) ha.le

private theorem four_le_annulusLower {a : ℝ} (ha : 0 < a) (j : ℕ) :
    4 * a ≤ annulusLower a j := by
  have h := lowUpper_le ha (j + 1)
  change lowLower a j ≤ a at h
  unfold annulusLower
  linarith

private theorem annulusWidth_pos {a : ℝ} (ha : 0 < a) (j : ℕ) :
    0 < annulusWidth a j := by
  unfold annulusWidth
  positivity

private theorem lowUpper_strictAnti {a : ℝ} (ha : 0 < a) : StrictAnti (lowUpper a) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij) ha

theorem lowBand_measurable (a : ℝ) (j : ℕ) : MeasurableSet (lowBand a j) :=
  (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

theorem lowBands_disjoint {a : ℝ} (ha : 0 < a) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (lowBand a i) (lowBand a j) := by
  have H (m n : ℕ) (hmn : m < n) : Disjoint (lowBand a m) (lowBand a n) := by
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    have hUpper : lowUpper a n ≤ lowLower a m :=
      (lowUpper_strictAnti ha).antitone (Nat.succ_le_of_lt hmn)
    exact hp.1.not_gt (hq.2.trans_le hUpper)
  rcases lt_or_gt_of_ne hij with h | h
  · exact H i j h
  · exact (H j i h).symm

private theorem annulus_gap {a : ℝ} (ha : 0 < a) (j : ℕ) :
    annulusUpper a j < annulusLower a (j + 1) := by
  have hexp : Real.exp (-(2 : ℝ) ^ (j + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hpow : (2 : ℝ)⁻¹ ^ (j + 4) < (2 : ℝ)⁻¹ ^ (j + 2) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hw : annulusWidth a j < lowLower a (j + 1) := by
    calc
      annulusWidth a j ≤ a * (2 : ℝ)⁻¹ ^ (j + 4) :=
        mul_le_of_le_one_right (by positivity) hexp
      _ < lowLower a (j + 1) := by
        change a * (2 : ℝ)⁻¹ ^ (j + 4) < (2 : ℝ)⁻¹ ^ (j + 2) * a
        rw [mul_comm a]
        exact mul_lt_mul_of_pos_right hpow ha
  have hhalf : lowLower a j = 2 * lowLower a (j + 1) := by
    unfold lowLower
    rw [pow_succ (2 : ℝ)⁻¹ (j + 1)]
    ring
  unfold annulusUpper annulusLower
  linarith

theorem annuli_disjoint {a : ℝ} (ha : 0 < a) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (annulus a i) (annulus a j) := by
  have H (m n : ℕ) (hmn : m < n) : Disjoint (annulus a m) (annulus a n) := by
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    have hLower : annulusLower a (m + 1) ≤ annulusLower a n := by
      have h := (lowUpper_strictAnti ha).antitone (Nat.succ_le_succ (Nat.succ_le_of_lt hmn))
      change lowLower a n ≤ lowLower a (m + 1) at h
      unfold annulusLower
      linarith
    exact hq.1.not_gt (hp.2.trans_le ((annulus_gap ha m).le.trans hLower))
  rcases lt_or_gt_of_ne hij with h | h
  · exact H i j h
  · exact (H j i h).symm

private def bumpArgument (a : ℝ) (j : ℕ) (k : Space3) : ℝ :=
  (‖k‖ ^ 2 - annulusLower a j ^ 2) * (annulusUpper a j ^ 2 - ‖k‖ ^ 2)

/-- A smooth radial bump positive throughout the prescribed annulus. -/
def bump (a : ℝ) (j : ℕ) (k : Space3) : ℝ :=
  expNegInvGlue (bumpArgument a j k)

theorem bump_smooth (a : ℝ) (j : ℕ) : ContDiff ℝ ∞ (bump a j) := by
  have hn : ContDiff ℝ ∞ (fun k : Space3 => ‖k‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact expNegInvGlue.contDiff.comp ((hn.sub contDiff_const).mul (contDiff_const.sub hn))

theorem bump_support {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Function.support (bump a j) = annulus a j := by
  have hl : 0 ≤ annulusLower a j := (by positivity : 0 ≤ 4 * a).trans
    (four_le_annulusLower ha j)
  have hlu : annulusLower a j < annulusUpper a j := by
    unfold annulusUpper
    exact lt_add_of_pos_right _ (annulusWidth_pos ha j)
  ext k
  have h₁ := sq_lt_sq₀ hl (norm_nonneg k)
  have h₂ := sq_lt_sq₀ (norm_nonneg k) (hl.trans hlu.le)
  have hp : 0 < bumpArgument a j k ↔ k ∈ annulus a j := by
    change 0 < (_ * _) ↔ _ ∧ _
    rw [mul_pos_iff]
    simp only [sub_pos, sub_neg, h₁, h₂]
    exact or_iff_left (fun hn => ((sq_lt_sq₀ hl (hl.trans hlu.le)).mpr hlu).not_gt (hn.2.trans hn.1))
  rw [Function.mem_support, ← hp]
  exact ⟨fun h => by
    by_contra! hn
    exact h (expNegInvGlue.zero_of_nonpos hn),
    fun h => (expNegInvGlue.pos_of_pos h).ne'⟩

theorem bump_pos {a : ℝ} (ha : 0 < a) {j : ℕ} {k : Space3} (hk : k ∈ annulus a j) :
    0 < bump a j k := by
  have hn : k ∈ Function.support (bump a j) := by rwa [bump_support ha]
  exact lt_of_le_of_ne (expNegInvGlue.nonneg _) (Function.mem_support.mp hn).symm

private theorem bump_zero_upper {a : ℝ} (ha : 0 < a) {j : ℕ} {k : Space3}
    (hk : annulusUpper a j ≤ ‖k‖) : bump a j k = 0 := by
  by_contra hn
  have hs : k ∈ Function.support (bump a j) := hn
  rw [bump_support ha] at hs
  exact hk.not_gt hs.2

private theorem bump_compact {a : ℝ} (ha : 0 < a) (j : ℕ) :
    HasCompactSupport (bump a j) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) _)
    (by
      rw [bump_support ha]
      intro k hk
      simpa using hk.2.le)

private theorem equalLegs {p : Space3} {r : ℝ} (hr : 0 < r) (hp : ‖p‖ / 3 ≤ r) :
    ∃ k : Shell 3, (∑ i, k i) = p ∧ ∀ i, ‖k i‖ = r := by
  let z : Space3 := WithLp.toLp 2 ![0, 0, ‖p‖]
  have hz : ‖z‖ = ‖p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg p)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [z]
  let U := (ℝ ∙ (z - p))ᗮ.reflection
  have hU : U z = p := Submodule.reflection_sub hz
  let d := Real.sqrt (r ^ 2 - (‖p‖ / 3) ^ 2)
  let t (i : Fin 3) : Space3 := d • triangle i + (1 / 3 : ℝ) • z
  have hsum : ∑ i, t i = z := by
    have hs : (∑ i, d • triangle i) = 0 := by rw [← Finset.smul_sum, triangle_sum, smul_zero]
    simp only [t, Finset.sum_add_distrib, hs, zero_add, Fin.sum_univ_three]
    rw [← add_smul, ← add_smul]
    norm_num
  have horth (i : Fin 3) : ⟪triangle i, z⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [triangle, z]
  have hd : d ^ 2 = r ^ 2 - (‖p‖ / 3) ^ 2 := Real.sq_sqrt
    (sub_nonneg.mpr ((sq_le_sq₀ (by positivity) hr.le).mpr hp))
  have ht (i : Fin 3) : ‖t i‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    change ‖d • triangle i + (1 / 3 : ℝ) • z‖ ^ 2 = r ^ 2
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      horth, triangle_norm, hz, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 3 : ℝ)), mul_one, hd]
    ring
  exact ⟨fun i => U (t i), by rw [← map_sum, hsum, hU], fun i => (U.norm_map _).trans (ht i)⟩

/-- The equal-length configuration exists on the closed low band. -/
theorem exists_annulusTriple {a : ℝ} (ha : 0 < a) {j : ℕ} {p : Space3}
    (hp : p ∈ closedLowBand a j) : ∃ k : Shell 3, (∑ i, k i) = p ∧
      ∀ i, k i ∈ annulus a j := by
  let r := annulusLower a j + annulusWidth a j / 2
  have hw := annulusWidth_pos ha j
  have hl := four_le_annulusLower ha j
  have hpr := hp.2.trans (lowUpper_le ha j)
  obtain ⟨k, hk, hr⟩ := equalLegs (p := p) (r := r) (by dsimp [r]; linarith)
    (by dsimp [r]; linarith)
  refine ⟨k, hk, fun i => ?_⟩
  change annulusLower a j < ‖k i‖ ∧ ‖k i‖ < annulusUpper a j
  rw [hr i]
  unfold annulusUpper
  dsimp [r]
  constructor <;> linarith

def fibreProduct (a : ℝ) (j : ℕ) (p : Space3) (v : MarkerRelative) : ℝ :=
  bump a j v.1 * bump a j v.2 * bump a j (p - (v.1 + v.2))

def mass (a : ℝ) (j : ℕ) (p : Space3) : ℝ :=
  ∫ v, fibreProduct a j p v ^ 2

def profile (a : ℝ) (j : ℕ) (p : Space3) (v : MarkerRelative) : ℝ :=
  fibreProduct a j p v / Real.sqrt (mass a j p)

private theorem fibreProduct_continuous (a : ℝ) (j : ℕ) :
    Continuous (fun z : Space3 × MarkerRelative => fibreProduct a j z.1 z.2) := by
  unfold fibreProduct
  have h := (bump_smooth a j).continuous
  exact ((h.comp (by fun_prop)).mul (h.comp (by fun_prop))).mul (h.comp (by fun_prop))

private theorem fibreProduct_continuous_fixed (a : ℝ) (j : ℕ) (p : Space3) :
    Continuous (fibreProduct a j p) := by
  unfold fibreProduct
  have h := (bump_smooth a j).continuous
  exact ((h.comp (by fun_prop)).mul (h.comp (by fun_prop))).mul (h.comp (by fun_prop))

private theorem productSq_integrable {a : ℝ} (ha : 0 < a) (j : ℕ) (p : Space3) :
    Integrable (fun v => fibreProduct a j p v ^ 2) := by
  have hc : HasCompactSupport (fibreProduct a j p) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Space3) (annulusUpper a j)).prod
        (isCompact_closedBall (0 : Space3) (annulusUpper a j)))
    intro v hv
    have h₁ : ‖v.1‖ ≤ annulusUpper a j := by
      by_contra! h
      exact hv (by simp [fibreProduct, bump_zero_upper ha h.le])
    have h₂ : ‖v.2‖ ≤ annulusUpper a j := by
      by_contra! h
      exact hv (by simp [fibreProduct, bump_zero_upper ha h.le])
    exact ⟨by simpa using h₁, by simpa using h₂⟩
  have hcSq : HasCompactSupport (fun v => fibreProduct a j p v ^ 2) := by
    rw [show (fun v => fibreProduct a j p v ^ 2) =
      fibreProduct a j p * fibreProduct a j p from funext fun _ => pow_two _]
    exact hc.mul_right
  exact ((fibreProduct_continuous_fixed a j p).pow 2).integrable_of_hasCompactSupport hcSq

theorem mass_pos {a : ℝ} (ha : 0 < a) {j : ℕ} {p : Space3} (hp : p ∈ closedLowBand a j) :
    0 < mass a j p := by
  obtain ⟨k, hsum, hk⟩ := exists_annulusTriple ha hp
  have hthird : p - (k 0 + k 1) = k 2 := by
    rw [← hsum, Fin.sum_univ_three, add_sub_cancel_left]
  have hf : 0 < fibreProduct a j p (k 0, k 1) := by
    simp only [fibreProduct, hthird]
    exact mul_pos (mul_pos (bump_pos ha (hk 0)) (bump_pos ha (hk 1))) (bump_pos ha (hk 2))
  exact integral_pos_of_integrable_nonneg_nonzero ((fibreProduct_continuous_fixed a j p).pow 2)
    (productSq_integrable ha j p) (fun _ => sq_nonneg _) (pow_ne_zero _ hf.ne')

theorem profile_unit {a : ℝ} (ha : 0 < a) {j : ℕ} {p : Space3} (hp : p ∈ closedLowBand a j) :
    Integrable (fun v => profile a j p v ^ 2) ∧ (∫ v, profile a j p v ^ 2) = 1 := by
  have hm := mass_pos ha hp
  refine ⟨?_, ?_⟩
  · simpa only [profile, div_pow] using
      (productSq_integrable ha j p).div_const ((Real.sqrt (mass a j p)) ^ 2)
  · simp only [profile, div_pow, integral_div, Real.sq_sqrt hm.le]
    exact div_self hm.ne'

private def bumpSquare (a : ℝ) (j : ℕ) (k : Space3) : ℝ := bump a j k ^ 2

private theorem mass_convolution {a : ℝ} (ha : 0 < a) (j : ℕ) (p : Space3) :
    mass a j p = (bumpSquare a j ⋆ (bumpSquare a j ⋆ bumpSquare a j)) p := by
  let f := bumpSquare a j
  change (∫ v : Space3 × Space3, fibreProduct a j p v ^ 2
    ∂(volume : Measure Space3).prod volume) = (f ⋆ (f ⋆ f)) p
  have hi := productSq_integrable ha j p
  change Integrable _ ((volume : Measure Space3).prod (volume : Measure Space3)) at hi
  rw [integral_prod _ hi, convolution_lsmul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  change (∫ v, fibreProduct a j p (u, v) ^ 2) = f u * (f ⋆ f) (p - u)
  rw [convolution_lsmul, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  simp only [fibreProduct, f, bumpSquare, smul_eq_mul, mul_pow, mul_assoc, sub_sub]

/-- The mass is smooth on all of momentum space, including the closed low band. -/
theorem mass_smooth {a : ℝ} (ha : 0 < a) (j : ℕ) : ContDiff ℝ ∞ (mass a j) := by
  let f := bumpSquare a j
  have hf : ContDiff ℝ ∞ f := (bump_smooth a j).pow 2
  have hc : HasCompactSupport f := by
    rw [show f = bump a j * bump a j from funext fun _ => pow_two _]
    exact (bump_compact ha j).mul_right
  have hi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hc
  have hg : ContDiff ℝ ∞ (f ⋆ f) := hc.contDiff_convolution_right _ hi.locallyIntegrable hf
  rw [show mass a j = f ⋆ (f ⋆ f) from funext (mass_convolution ha j)]
  exact (hc.convolution _ hc).contDiff_convolution_right _ hi.locallyIntegrable hg

theorem normalization_smoothAt {a : ℝ} (ha : 0 < a) {j : ℕ} {p : Space3}
    (hp : p ∈ closedLowBand a j) : ContDiffAt ℝ ∞ (fun q => Real.sqrt (mass a j q)) p :=
  (mass_smooth ha j).contDiffAt.sqrt (mass_pos ha hp).ne'


theorem profile_smoothAt {a : ℝ} (ha : 0 < a) {j : ℕ} {p : Space3}
    (hp : p ∈ closedLowBand a j) (v : MarkerRelative) :
    ContDiffAt ℝ ∞ (fun z : Space3 × MarkerRelative => profile a j z.1 z.2) (p, v) := by
  have hb := bump_smooth a j
  have hProd : ContDiff ℝ ∞ (fun z : Space3 × MarkerRelative => fibreProduct a j z.1 z.2) := by
    unfold fibreProduct
    exact ((hb.comp (by fun_prop)).mul (hb.comp (by fun_prop))).mul (hb.comp (by fun_prop))
  have hm : ContDiff ℝ ∞ (fun z : Space3 × MarkerRelative => mass a j z.1) :=
    (mass_smooth ha j).comp contDiff_fst
  have hn : ContDiffAt ℝ ∞ (fun z : Space3 × MarkerRelative =>
      Real.sqrt (mass a j z.1)) (p, v) := hm.contDiffAt.sqrt (mass_pos ha hp).ne'
  unfold profile
  exact hProd.contDiffAt.div hn (Real.sqrt_pos_of_pos (mass_pos ha hp)).ne'

private theorem profile_measurable {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Measurable (fun z : Space3 × MarkerRelative => profile a j z.1 z.2) :=
  (fibreProduct_continuous a j).measurable.div (Real.continuous_sqrt.measurable.comp
    ((mass_smooth ha j).continuous.measurable.comp measurable_fst))

def total (k : Shell 3) : Space3 := ∑ i, k i

private theorem total_quasiPreserving :
    Measure.QuasiMeasurePreserving total (volume : Measure (Shell 3)) (volume : Measure Space3) := by
  have h := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure MarkerRelative))).comp
    oneDateMarkerChart_preserving.quasiMeasurePreserving
  have he : Prod.fst ∘ oneDateMarkerChart = total := by
    funext k
    simp [Function.comp_apply, oneDateMarkerChart_apply, total]
  rwa [he] at h

/-- Scalar conversion in the three ordered outgoing momentum coordinates. -/
def wave (a : ℝ) (j : ℕ) (η : Space3 → ℂ) (k : Shell 3) : ℂ :=
  let z := oneDateMarkerChart k
  η z.1 * (profile a j z.1 z.2 : ℂ)

theorem wave_formula (a : ℝ) (j : ℕ) (η : Space3 → ℂ) (k : Shell 3) :
    wave a j η k = η (total k) *
      ((∏ i, bump a j (k i)) / Real.sqrt (mass a j (total k)) : ℝ) := by
  unfold wave total
  rw [oneDateMarkerChart_apply]
  simp only [profile, fibreProduct, Fin.prod_univ_three, Fin.sum_univ_three, add_sub_cancel_left]

theorem wave_perm (a : ℝ) (j : ℕ) (η : Space3 → ℂ) (k : Shell 3) (π : Equiv.Perm (Fin 3)) :
    wave a j η (k ∘ π) = wave a j η k := by
  simp only [wave_formula, total, Function.comp_apply]
  rw [Equiv.sum_comp π k, Equiv.prod_comp π (fun i => bump a j (k i))]

theorem wave_support {a : ℝ} (ha : 0 < a) {j : ℕ} {η : Space3 → ℂ} {k : Shell 3}
    (hk : wave a j η k ≠ 0) : η (total k) ≠ 0 ∧ ∀ i, k i ∈ annulus a j := by
  rw [wave_formula] at hk
  refine ⟨fun he => hk (by rw [he, zero_mul]), fun i => ?_⟩
  rw [← bump_support ha]
  intro hz
  exact hk (by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_div,
      Complex.ofReal_zero, mul_zero])

theorem mass_rotation (a : ℝ) (j : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) :
    mass a j (R p) = mass a j p := by
  let E := R.toHomeomorph.toMeasurableEquiv.prodCongr R.toHomeomorph.toMeasurableEquiv
  have hE : MeasurePreserving E := R.measurePreserving.prod R.measurePreserving
  unfold mass
  rw [← hE.integral_comp E.measurableEmbedding]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    change fibreProduct a j (R p) (R v.1, R v.2) ^ 2 = _
    simp only [fibreProduct, bump, bumpArgument, ← map_add, ← map_sub, LinearIsometryEquiv.norm_map]

theorem wave_rotation (a : ℝ) (j : ℕ) (η : Space3 → ℂ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell 3) :
    wave a j η (R ∘ k) = wave a j (η ∘ R) k := by
  simp only [wave_formula, total, Function.comp_apply, ← map_sum, mass_rotation, bump,
    bumpArgument, LinearIsometryEquiv.norm_map]

theorem wave_conj (a : ℝ) (j : ℕ) (η : Space3 → ℂ) (k : Shell 3) :
    wave a j (star ∘ η) k = star (wave a j η k) := by
  simp [wave_formula, star_mul, mul_comm]

/-- A multiplier of the incident momentum acts as the same multiplier of
the sum of all outgoing momenta, pointwise. -/
theorem wave_total_multiplier (a : ℝ) (j : ℕ) (g η : Space3 → ℂ) (k : Shell 3) :
    wave a j (fun p => g p * η p) k = g (total k) * wave a j η k := by
  simp only [wave_formula, mul_assoc]

private theorem wave_aestronglyMeasurable {a : ℝ} (ha : 0 < a) (j : ℕ)
    {η : Space3 → ℂ} (hη : AEStronglyMeasurable η volume) :
    AEStronglyMeasurable (wave a j η) volume := by
  have h := hη.comp_quasiMeasurePreserving total_quasiPreserving
  have hprof := (Complex.continuous_ofReal.measurable.comp (profile_measurable ha j)).comp
    oneDateMarkerChart.measurable
  have ht : (fun k => η (oneDateMarkerChart k).1) = η ∘ total := by
    funext k
    rw [oneDateMarkerChart_apply]
    rfl
  unfold wave
  rw [← ht] at h
  exact h.mul hprof.aestronglyMeasurable

/-- Fubini in Lebesgue total and relative coordinates preserves the
squared norm of every almost everywhere supported complex envelope. -/
theorem wave_normSq {a : ℝ} (ha : 0 < a) {j : ℕ} {η : Space3 → ℂ}
    (hη : AEStronglyMeasurable η volume) (hSq : Integrable (fun p => ‖η p‖ ^ 2))
    (hSupp : ∀ᵐ p ∂volume, η p ≠ 0 → p ∈ closedLowBand a j) :
    Integrable (fun k => ‖wave a j η k‖ ^ 2) ∧
      (∫ k, ‖wave a j η k‖ ^ 2) = ∫ p, ‖η p‖ ^ 2 := by
  let f (z : Space3 × MarkerRelative) := ‖η z.1‖ ^ 2 * profile a j z.1 z.2 ^ 2
  have hf : AEStronglyMeasurable f ((volume : Measure Space3).prod (volume : Measure MarkerRelative)) :=
    ((hη.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).norm.pow 2).mul
      ((profile_measurable ha j).pow_const 2).aestronglyMeasurable
  have hfib : ∀ᵐ p ∂volume,
      Integrable (fun v => f (p, v)) ∧ (∫ v, f (p, v)) = ‖η p‖ ^ 2 := by
    filter_upwards [hSupp] with p hp
    by_cases hz : η p = 0
    · simp [f, hz]
    · obtain ⟨hi, hI⟩ := profile_unit ha (hp hz)
      exact ⟨hi.const_mul (‖η p‖ ^ 2), by simp only [f, integral_const_mul, hI, mul_one]⟩
  have hInt : Integrable f ((volume : Measure Space3).prod (volume : Measure MarkerRelative)) := by
    refine (integrable_prod_iff hf).2 ⟨hfib.mono fun _ h => h.1, ?_⟩
    refine hSq.congr ?_
    filter_upwards [hfib] with p hp
    rw [← hp.2]
    apply integral_congr_ae
    exact .of_forall fun v => (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
  have hEq (k : Shell 3) : ‖wave a j η k‖ ^ 2 = f (oneDateMarkerChart k) := by
    simp only [wave, f, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [hEq]
  refine ⟨(oneDateMarkerChart_preserving.integrable_comp_emb
    oneDateMarkerChart.measurableEmbedding).2 hInt, ?_⟩
  rw [oneDateMarkerChart_preserving.integral_comp oneDateMarkerChart.measurableEmbedding]
  exact (integral_prod _ hInt).trans (integral_congr_ae (hfib.mono fun _ h => h.2))


abbrev MomentumL2 := Lp ℂ 2 (volume : Measure Space3)

abbrev ThreeScalarL2 := Lp ℂ 2 (volume : Measure (Shell 3))

/-- The incident complex Lebesgue space localized to the open dyad. -/
def lowSpace (a : ℝ) (j : ℕ) : Submodule ℂ MomentumL2 where
  carrier := {η | ∀ᵐ p ∂(volume : Measure Space3), p ∉ lowBand a j → η p = 0}
  zero_mem' := (Lp.coeFn_zero ℂ 2 (volume : Measure Space3)).mono fun _ h _ => h
  add_mem' := by
    intro η ξ hη hξ
    filter_upwards [hη, hξ, Lp.coeFn_add η ξ] with p hp hq hpq ho
    simp only [hpq, Pi.add_apply, hp ho, hq ho, add_zero]
  smul_mem' := by
    intro c η hη
    filter_upwards [hη, Lp.coeFn_smul c η] with p hp hc ho
    simp only [hc, Pi.smul_apply, hp ho, smul_zero]

private theorem lowSpace_support {a : ℝ} {j : ℕ} (η : lowSpace a j) :
    ∀ᵐ p ∂(volume : Measure Space3), η.1 p ≠ 0 → p ∈ lowBand a j := by
  have h := η.2
  filter_upwards [h] with p hp hn
  by_contra ho
  exact hn (hp ho)

private theorem lowSpace_normSq {a : ℝ} (ha : 0 < a) {j : ℕ} (η : lowSpace a j) :
    Integrable (fun k => ‖wave a j η.1 k‖ ^ 2) ∧
      (∫ k, ‖wave a j η.1 k‖ ^ 2) = ∫ p, ‖η.1 p‖ ^ 2 := by
  have hm := Lp.aestronglyMeasurable η.1
  have hi := (memLp_two_iff_integrable_sq_norm hm).mp (Lp.memLp η.1)
  exact wave_normSq ha hm hi ((lowSpace_support η).mono fun _ h hn => ⟨(h hn).1.le, (h hn).2.le⟩)

private theorem wave_memLp {a : ℝ} (ha : 0 < a) {j : ℕ} (η : lowSpace a j) :
    MemLp (wave a j η.1) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (wave_aestronglyMeasurable ha j (Lp.aestronglyMeasurable η.1))).mpr
    (lowSpace_normSq ha η).1

private def convertLp {a : ℝ} (ha : 0 < a) {j : ℕ} (η : lowSpace a j) : ThreeScalarL2 :=
  (wave_memLp ha η).toLp (wave a j η.1)

private theorem convertLp_coe {a : ℝ} (ha : 0 < a) {j : ℕ} (η : lowSpace a j) :
    convertLp ha η =ᵐ[(volume : Measure (Shell 3))] wave a j η.1 :=
  (wave_memLp ha η).coeFn_toLp

private theorem normSq_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X} (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  exact integral_congr_ae (.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm)

/-- The prescribed normalized profile induces a complex-linear isometry on
the full incident L² subspace of a fixed open dyad. -/
def isometry {a : ℝ} (ha : 0 < a) (j : ℕ) : lowSpace a j →ₗᵢ[ℂ] ThreeScalarL2 where
  toFun := convertLp ha
  map_add' := by
    intro η ξ
    apply Lp.ext
    have hadd := total_quasiPreserving.ae_eq_comp (Lp.coeFn_add η.1 ξ.1)
    filter_upwards [convertLp_coe ha (η + ξ), convertLp_coe ha η, convertLp_coe ha ξ,
      Lp.coeFn_add (convertLp ha η) (convertLp ha ξ), hadd] with k h hη hξ hpq he
    change (convertLp ha (η + ξ)) k = _
    rw [h, hpq, Pi.add_apply, hη, hξ]
    simp only [wave_formula]
    change (η.1 + ξ.1) (total k) * _ = _
    simp only [Function.comp_apply] at he
    rw [he, Pi.add_apply, add_mul]
  map_smul' := by
    intro c η
    apply Lp.ext
    have hsmul := total_quasiPreserving.ae_eq_comp (Lp.coeFn_smul c η.1)
    filter_upwards [convertLp_coe ha (c • η), convertLp_coe ha η,
      Lp.coeFn_smul c (convertLp ha η), hsmul] with k h hη hc he
    change (convertLp ha (c • η)) k = (c • convertLp ha η) k
    rw [h, hc, Pi.smul_apply, hη]
    simp only [wave_formula]
    change (c • η.1) (total k) * _ = _
    simp only [Function.comp_apply] at he
    rw [he, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  norm_map' := by
    intro η
    change ‖convertLp ha η‖ = ‖η.1‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [normSq_L2, normSq_L2]
    refine (integral_congr_ae ((convertLp_coe ha η).mono fun k hk => ?_)).trans
      (lowSpace_normSq ha η).2
    rw [hk]

theorem isometry_apply_ae {a : ℝ} (ha : 0 < a) {j : ℕ} (η : lowSpace a j) :
    isometry ha j η =ᵐ[(volume : Measure (Shell 3))] wave a j η.1 :=
  convertLp_coe ha η

theorem isometry_support {a : ℝ} (ha : 0 < a) {j : ℕ} (η : lowSpace a j) :
    ∀ᵐ k ∂(volume : Measure (Shell 3)), (isometry ha j η) k ≠ 0 →
      total k ∈ lowBand a j ∧ ∀ i, k i ∈ annulus a j := by
  filter_upwards [isometry_apply_ae ha η, total_quasiPreserving.ae (lowSpace_support η)]
    with k h hk hn
  have hs := wave_support ha (h ▸ hn)
  exact ⟨hk hs.1, hs.2⟩

theorem isometry_perm {a : ℝ} (ha : 0 < a) {j : ℕ} (η : lowSpace a j)
    (π : Equiv.Perm (Fin 3)) :
    ∀ᵐ k ∂(volume : Measure (Shell 3)), (isometry ha j η) (k ∘ π) = (isometry ha j η) k := by
  have he := isometry_apply_ae ha η
  filter_upwards [he, (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae he] with k hk hπ
  exact hπ.trans ((wave_perm a j η.1 k π).trans hk.symm)

/-- Multiplication by a total momentum symbol passes through the L² map.
The two incident columns are assumed to belong to the stated L² dyad. -/
theorem isometry_total_multiplier {a : ℝ} (ha : 0 < a) {j : ℕ} (g : Space3 → ℂ)
    (η ξ : lowSpace a j) (hξ : ∀ᵐ p ∂(volume : Measure Space3), ξ.1 p = g p * η.1 p) :
    ∀ᵐ k ∂(volume : Measure (Shell 3)),
      (isometry ha j ξ) k = g (total k) * (isometry ha j η) k := by
  filter_upwards [isometry_apply_ae ha η, isometry_apply_ae ha ξ,
    total_quasiPreserving.ae hξ] with k hη hξ' hk
  rw [hξ', hη]
  simp only [wave_formula, hk, mul_assoc]

theorem isometry_label_orthogonal {a : ℝ} (ha : 0 < a) {i j : ℕ} (hij : i ≠ j)
    (η : lowSpace a i) (ξ : lowSpace a j) :
    inner ℂ (isometry ha i η) (isometry ha j ξ) = 0 := by
  rw [L2.inner_def, ← integral_zero (Shell 3) ℂ]
  apply integral_congr_ae
  filter_upwards [isometry_support ha η, isometry_support ha ξ] with k hk hk'
  by_cases h : (isometry ha i η) k = 0
  · rw [h, inner_zero_left]
  · have h' : (isometry ha j ξ) k = 0 := by
      by_contra hn
      exact Set.disjoint_left.mp (annuli_disjoint ha hij) ((hk h).2 0) ((hk' hn).2 0)
    rw [h', inner_zero_right]

end QG.Scalar.Fields.ScalarConversion
