import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonSobolev

/-! Real scalar and Cotton potentials for the first surviving white momentum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.Boson QG.Boson.Labels QG.Recognition

namespace QG.Scalar.Evaporation.TerminalContractedPotentials

open TerminalCompactLabels TerminalCottonInverse TerminalContractedShell
open TerminalContractedShellMembership TerminalOuterLocalization TerminalShellAmplitude
open TerminalMarkedKernel TerminalMarkedProjection
open TerminalCottonSobolev (coordDeriv scalarSobolevSq_eq potentialSobolevSq_eq_sum)
open scoped LineDeriv
open QG.Boson.TensorTests (screenCoordinate measurable_screenCoordinate contDiffAt_screenCoordinate)

open private CompactBandComponent.mul_left from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse
open private whiteTestSpectrum_real potentialSpectrum_sub_cut from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership

set_option maxHeartbeats 650000

/-- A first-slot Cartesian column, with the spectator momentum and component fixed. -/
def column (F : SpinPair → Plane → ℂ) (p : Space3) (j : Component) : Amp :=
  fun k a => F (a, j) (k, p)

/-- The correction converting the common Cauchy normalization to scalar
momentum and TT position. Its choice of common slot is independent of the
resulting physical potential. -/
def slotAdjustment (b : Bool) (a : Component) (k : Space3) : ℂ :=
  if b then (if a = sc then 1 else ((‖k‖ : ℝ) : ℂ)⁻¹)
  else (if a = sc then ‖k‖ else 1)

/-- Express the mixed white column in the common-slot parameterization. -/
def adjustedSpectrum (b : Bool) (A : Amp) : Amp :=
  fun k a => slotAdjustment b a k * A k a

private theorem adjustedSpectrum_band (b : Bool) {A : Amp} (hA : CompactBand A) :
    CompactBand (adjustedSpectrum b A) := by
  intro a
  apply CompactBandComponent.mul_left (hA a)
  intro k hk
  have hn : ContDiffAt ℝ ∞ (fun l : Space3 => ((‖l‖ : ℝ) : ℂ)) k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k (contDiffAt_norm ℝ hk)
  have hInv : ContDiffAt ℝ ∞ (fun l : Space3 => ((‖l‖ : ℝ) : ℂ)⁻¹) k :=
    hn.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk))
  unfold slotAdjustment
  cases b <;> by_cases ha : a = sc
  · simpa [ha] using hn
  · simpa [ha] using
      (contDiffAt_const (𝕜 := ℝ) (c := (1 : ℂ)) (x := k) (n := ∞))
  · simpa [ha] using
      (contDiffAt_const (𝕜 := ℝ) (c := (1 : ℂ)) (x := k) (n := ∞))
  · simpa [ha] using hInv

private theorem adjustedSpectrum_screen (b : Bool) {A : Amp} (hA : ∀ k, Screen k (A k)) :
    ∀ k, Screen k (adjustedSpectrum b A k) := by
  intro k
  cases b
  · simpa only [Screen, adjustedSpectrum, slotAdjustment, Bool.false_eq_true, tt, sc,
      reduceCtorEq, ite_false, one_mul] using hA k
  · simpa only [Screen, adjustedSpectrum, slotAdjustment, ite_true, tt, sc, reduceCtorEq,
      ite_false, Pi.smul_apply, smul_eq_mul] using screen_smul (((‖k‖ : ℝ) : ℂ)⁻¹) (hA k)

private theorem freeFlight_zero_eq (A : Amp) : freeFlight 0 A = A := by
  funext k a
  simp [freeFlight]

/-- The exact inverse white half-weight for each physical slot. -/
def inverseWhiteFactor (h : ℝ) (a : Component) (k : Space3) : ℂ :=
  if a = sc then (slotWeight h true k : ℂ) else (slotWeight h false k : ℂ)

private theorem slotAdjustment_eq (h : ℝ) (b : Bool) (a : Component) (k : Space3) :
    (slotWeight h b k : ℂ) * slotAdjustment b a k = inverseWhiteFactor h a k := by
  cases b <;> by_cases ha : a = sc
  · simp only [ha, slotWeight, Bool.false_eq_true, ite_false, ite_true,
      slotAdjustment, inverseWhiteFactor, Complex.ofReal_div]
    by_cases hk : k = 0
    · simp [hk]
    · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk))
  · simp [slotAdjustment, inverseWhiteFactor, ha]
  · simp [slotAdjustment, inverseWhiteFactor, ha]
  · simp [slotAdjustment, inverseWhiteFactor, slotWeight, ha, div_eq_mul_inv]

private theorem inverseWhiteFactor_even (h : ℝ) (a : Component) (k : Space3) :
    conj (inverseWhiteFactor h a (-k)) = inverseWhiteFactor h a k := by
  by_cases ha : a = sc <;>
    simp [inverseWhiteFactor, ha, slotWeight_neg]

private theorem inverseWhiteFactor_cancel {h : ℝ} (hh : 0 < h) {k : Space3} (hk : k ≠ 0)
    (a : Component) :
    (fieldScale h * ((if a = sc then momentumWeight k else positionWeight k : ℝ) : ℂ)) *
      inverseWhiteFactor h a k = 1 := by
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hρ : (Real.sqrt ‖k‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hkn).ne'
  have hν : (Real.sqrt (2 * h) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hk' : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkn.ne'
  have hρ₂ : (Real.sqrt ‖k‖ : ℂ) * (Real.sqrt ‖k‖ : ℂ) = (‖k‖ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hkn.le
  by_cases ha : a = sc
  · simp only [ha, ite_true, inverseWhiteFactor, slotWeight, fieldScale, momentumWeight, positionWeight, Real.sqrt_mul (show 0 ≤ 2 * h by positivity),
      Complex.ofReal_inv, Complex.ofReal_mul]
    field_simp [hρ, hν, hk']
  · simp only [ha, ite_false, inverseWhiteFactor, slotWeight,
      Bool.false_eq_true, fieldScale, positionWeight, Real.sqrt_mul (show 0 ≤ 2 * h by positivity),
      Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hρ, hν, hk']
    linear_combination hρ₂

/-- The complex symbol of the real scalar and symmetric tensor potentials
before the spatial cutoff. The common position inverse acts on the tensor
and the scalar receives the exact extra momentum factor. -/
def preCottonSpectrum (h : ℝ) (A : Amp) : Amp :=
  fun k => inverseCotton k (fun a => inverseWhiteFactor h a k * A k a)

private theorem preCottonSpectrum_eq (h : ℝ) (b : Bool) (A : Amp) :
    potentialSymbol h b (adjustedSpectrum b A) = preCottonSpectrum h A := by
  funext k
  rw [potentialSymbol, ← inverseCotton_smul]
  unfold preCottonSpectrum
  congr 1
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, adjustedSpectrum, ← mul_assoc, slotAdjustment_eq]

theorem preCottonSpectrum_band {h : ℝ} (hh : 0 < h) {A : Amp} (hA : CompactBand A) :
    CompactBand (preCottonSpectrum h A) := by
  rw [← preCottonSpectrum_eq h false A]
  exact potentialSymbol_band hh false (adjustedSpectrum_band false hA)

private theorem white_quadrature {h : ℝ} (hh : 0 < h) {A : Amp} (hA : CompactBand A)
    (b : Bool) (k : Space3) (a : Component) :
    fieldScale h * ((if a = sc then momentumWeight k else positionWeight k : ℝ) : ℂ) *
      fibreQuadrature b (weightedSpectrum h b 0 (adjustedSpectrum b A)) k a =
      fibreQuadrature b A k a := by
  have hWeight (l : Space3) :
      weightedSpectrum h b 0 (adjustedSpectrum b A) l a =
      inverseWhiteFactor h a l * A l a := by
    rw [weightedSpectrum, freeFlight_zero_eq]
    simp only [adjustedSpectrum, Pi.smul_apply, smul_eq_mul, ← mul_assoc, slotAdjustment_eq]
  by_cases hk : k = 0
  · subst k
    have hz := image_eq_zero_of_notMem_tsupport (hA a).away
    cases b <;>
      simp [fibreQuadrature, realMate, hWeight, hz]
  · have hCancel := inverseWhiteFactor_cancel hh hk a
    have hMate :
        realMate (weightedSpectrum h b 0 (adjustedSpectrum b A)) k a =
        inverseWhiteFactor h a k * realMate A k a := by
      simp only [realMate, hWeight, map_mul, inverseWhiteFactor_even]
    cases b
    · simp only [fibreQuadrature, Bool.false_eq_true, ite_false, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, hWeight, hMate]
      linear_combination ((A k a + realMate A k a) / 2) * hCancel
    · simp only [fibreQuadrature, ite_true, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, hWeight, hMate]
      linear_combination (Complex.I / 2 * (realMate A k a - A k a)) * hCancel

private theorem quadrature_recombine (A : Amp) (k : Space3) (a : Component) :
    fibreQuadrature false A k a + Complex.I * fibreQuadrature true A k a = A k a := by
  simp only [fibreQuadrature, Bool.false_eq_true, ite_false, ite_true,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination ((realMate A k a - A k a) / 2) * Complex.I_sq

/-- Real Cauchy potentials for a smooth positive-band white column, with the
pointwise spatial formulas needed to cut them before Cotton reconstruction. -/
theorem exists_whiteCauchyPotential (c : Constants) {A : Amp} (hA : CompactBand A)
    (hS : ∀ k, Screen k (A k)) (b : Bool) :
    ∃ u : CauchyTests,
      (∀ k a, whiteTestSpectrum c.hbar u k a = fibreQuadrature b A k a) ∧
      (∀ x, u.scalar x = quadrature b
        (positionWave (fun k => preCottonSpectrum c.hbar A k sc) 0 x)) ∧
      (∀ i j x, u.potential i j x = quadrature b
        (positionWave (fun k => preCottonSpectrum c.hbar A k (tt i j)) 0 x)) := by
  obtain ⟨v, hv, hs, ht⟩ := exists_cauchySlot c.quantum (adjustedSpectrum_band b hA)
    (adjustedSpectrum_screen b hS) 0 b
  simp only [preCottonSpectrum_eq] at hs ht
  refine ⟨v, fun k a => ?_, hs, ht⟩
  rw [whiteTestSpectrum, hv]
  exact white_quadrature c.quantum hA b k a

private theorem compactBandComponent_add {f g : Space3 → ℂ}
    (hf : CompactBandComponent f) (hg : CompactBandComponent g) :
    CompactBandComponent (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact,
    fun h => (tsupport_add f g h).elim hf.away hg.away⟩

private theorem compactBandComponent_sum {ι : Type*} (s : Finset ι) (f : ι → Space3 → ℂ)
    (hf : ∀ i ∈ s, CompactBandComponent (f i)) : CompactBandComponent (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (show CompactBandComponent (0 : Space3 → ℂ) from ⟨contDiff_const, by simp [HasCompactSupport], by simp⟩)
  | insert i s hi hIH =>
    rw [Finset.sum_insert hi]
    exact compactBandComponent_add (hf i (Finset.mem_insert_self _ _))
      (hIH fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem screenFirst_column_band {F : SpinPair → Plane → ℂ} {p : Space3} {j : Component}
    (hF : CompactBand (column F p j)) :
    CompactBand (column (screenFirst F) p j) := by
  intro a
  have he : (fun k => column (screenFirst F) p j k a) =
      ∑ b : Component, fun k => screenCoordinate b k a * F (b, j) (k, p) := by
    funext k
    simp only [column, screenFirst, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    exact mul_comm _ _
  rw [he]
  exact compactBandComponent_sum _ _ fun b _ =>
    CompactBandComponent.mul_left (hF b) (fun k hk => contDiffAt_screenCoordinate b a hk)

theorem screenFirst_ae_congr {F G : SpinPair → Plane → ℂ}
    (hFG : ∀ i, F i =ᵐ[volume] G i) (i : SpinPair) :
    screenFirst F i =ᵐ[volume] screenFirst G i := by
  have h := ae_all_iff.mpr (fun a : Component => hFG (a, i.2))
  filter_upwards [h] with q hq
  unfold screenFirst
  exact Finset.sum_congr rfl fun a _ => by rw [hq a]

/-- The installed Cartesian contraction supplies both real columns whenever
its positive-band physical symbol representative is available. The spatial
formulas hold on that representative, including the exact Cotton inverse. -/
theorem exists_contractedPotentials {c : Constants} (A : Shear c) (x : realFrameSpace)
    (F : SpinPair → Plane → ℂ) (hF : ∀ i, contractedMomentum A x i =ᵐ[volume] F i)
    (hBand : ∀ p j, CompactBand (column F p j)) :
    ∃ U V : Space3 → Component → CauchyTests,
      (∀ i, screenFirst (contractedMomentum A x) i =ᵐ[volume] potentialSpectrum c.hbar U V i) ∧
      (∀ i q, screenFirst F i q = potentialSpectrum c.hbar U V i q) ∧
      (∀ p j y, (U p j).scalar y = quadrature false (partialPosition
        (fun q => preCottonSpectrum c.hbar (column (screenFirst F) q.2 j) q.1 sc) (y, p))) ∧
      (∀ p j y, (V p j).scalar y = quadrature true (partialPosition
        (fun q => preCottonSpectrum c.hbar (column (screenFirst F) q.2 j) q.1 sc) (y, p))) ∧
      (∀ p j a b y, (U p j).potential a b y = quadrature false (partialPosition
        (fun q => preCottonSpectrum c.hbar (column (screenFirst F) q.2 j) q.1 (tt a b)) (y, p))) ∧
      (∀ p j a b y, (V p j).potential a b y = quadrature true (partialPosition
        (fun q => preCottonSpectrum c.hbar (column (screenFirst F) q.2 j) q.1 (tt a b)) (y, p))) := by
  let B := column (screenFirst F)
  have hb (p : Space3) (j : Component) : CompactBand (B p j) :=
    screenFirst_column_band (hBand p j)
  have hS (p : Space3) (j : Component) (k : Space3) : Screen k (B p j k) :=
    screenFirst_screen F (k, p) j
  choose U hu huS huT using fun p j => exists_whiteCauchyPotential c (hb p j) (hS p j) false
  choose V hv hvS hvT using fun p j => exists_whiteCauchyPotential c (hb p j) (hS p j) true
  have hWave (p : Space3) (j a : Component) (y : Space3) :
      positionWave (fun k => preCottonSpectrum c.hbar (B p j) k a) 0 y =
        partialPosition (fun q => preCottonSpectrum c.hbar (B q.2 j) q.1 a) (y, p) := by
    rw [partialPosition_integral]
    unfold positionWave
    rw [Complex.real_smul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      simp [cartesianPhase, cis, real_inner_comm y k, mul_comm Complex.I]
  have hSpec (i : SpinPair) (q : Plane) :
      screenFirst F i q = potentialSpectrum c.hbar U V i q := by
    unfold potentialSpectrum
    rw [hu, hv, quadrature_recombine]
    rfl
  refine ⟨U, V, fun i => (screenFirst_ae_congr hF i).trans (ae_of_all _ (hSpec i)), hSpec,
    fun p j y => (huS p j y).trans (congrArg _ (hWave p j sc y)),
    fun p j y => (hvS p j y).trans (congrArg _ (hWave p j sc y)),
    fun p j a b y => (huT p j a b y).trans (congrArg _ (hWave p j (tt a b) y)),
    fun p j a b y => (hvT p j a b y).trans (congrArg _ (hWave p j (tt a b) y))⟩

/-- The spatial (L^1) and (L^2) terms controlling the negative scalar
half-weight with the physical Fourier normalization. -/
def scalarSpatialBudget (f : Test) : ℝ :=
  2 * Real.pi * ((2 * Real.pi) ^ (-3 / 2 : ℝ) * ∫ y, ‖f y‖) ^ 2 + ∫ y, ‖f y‖ ^ 2

/-- The spatial (L^2) mass and fourth coordinate derivatives of the symmetric
potential, before Cotton reconstruction applies three derivatives. -/
def tensorSpatialBudget (S : TensorTest) : ℝ :=
  ∑ i : Axis, ∑ j : Axis, ((∫ y, ‖S i j y‖ ^ 2) +
    ∑ w : Fin 4 → Axis, ∫ y, ‖coordDeriv w (S i j) y‖ ^ 2)

theorem tensorSpatialBudget_eq (S : TensorTest) :
    tensorSpatialBudget S = potentialSobolevSq 4 S := by
  rw [potentialSobolevSq_eq_sum]
  simp_rw [scalarSobolevSq_eq]
  rfl

/-- The component bound keeps the scalar infrared price separate from the TT
positive half-weight and the Cotton derivatives. -/
def cauchySpatialBudget (u : CauchyTests) (a : Component) : ℝ :=
  if a = sc then scalarSpatialBudget u.scalar else 12 ^ 2 * tensorSpatialBudget u.potential

private theorem whiteTestSpectrum_sq_density (h : ℝ) (u : CauchyTests) (k : Space3) (a : Component) :
    ‖whiteTestSpectrum h u k a‖ ^ 2 = ‖fieldScale h‖ ^ 2 *
      ((if a = sc then ‖k‖⁻¹ else ‖k‖) * ‖fourierSlice u.slice k a‖ ^ 2) := by
  unfold whiteTestSpectrum
  by_cases ha : a = sc
  · rw [ite_eq_left ha, ite_eq_left ha]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, momentumWeight,
      inv_pow, positionWeight, Real.sq_sqrt (norm_nonneg k), mul_assoc]
  · rw [ite_eq_right ha, ite_eq_right ha]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, positionWeight,
      Real.sq_sqrt (norm_nonneg k), mul_assoc]

theorem whiteTestSpectrum_sq_le_derivatives (h : ℝ) (u : CauchyTests) (a : Component) :
    (∫ k, ‖whiteTestSpectrum h u k a‖ ^ 2) ≤ ‖fieldScale h‖ ^ 2 * cauchySpatialBudget u a := by
  simp_rw [whiteTestSpectrum_sq_density, integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases a with ⟨i, j⟩ | a
  · change (∫ k, ‖k‖ * ‖fourierSlice u.slice k (tt i j)‖ ^ 2) ≤
      12 ^ 2 * tensorSpatialBudget u.potential
    simp_rw [fourierSlice_component]
    change (∫ k, ‖k‖ * ‖transformSchwartz (cottonTest u.potential i j) k‖ ^ 2) ≤ _
    rw [← positionToLp_norm_sq, tensorSpatialBudget_eq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (cotton_positionToLp_le u.potential i j) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (potentialSobolevSq_nonneg 4 _)])
  · cases a
    change (∫ k, ‖k‖⁻¹ * ‖fourierSlice u.slice k sc‖ ^ 2) ≤ scalarSpatialBudget u.scalar
    simp_rw [fourierSlice_component]
    change (∫ k, ‖k‖⁻¹ * ‖transformSchwartz u.scalar k‖ ^ 2) ≤ _
    rw [← momentumToLp_norm_sq]
    exact momentumToLp_sq_le_spatial u.scalar

private theorem whiteCauchy_memLp (c : Constants) (u : CauchyTests) (a : Component) :
    MemLp (fun k => whiteTestSpectrum c.hbar u k a) 2 volume :=
  (whiteTestSpectrum_real c u).1.1 a

/-- Each real Cauchy spectrum is integrable in the first momentum. On the
unit ball use the physical square-integrability. Outside it the half-weights
are bounded by a linear weight, with all polynomial moments of the
Schwartz Fourier transform integrable. -/
theorem whiteTestSpectrum_integrable (c : Constants) (u : CauchyTests) (a : Component) :
    Integrable (fun k => whiteTestSpectrum c.hbar u k a) := by
  let B := Metric.ball (0 : Space3) 1
  rw [← integrableOn_univ, ← Set.union_compl_self B, integrableOn_union]
  have hL2 := whiteCauchy_memLp c u a
  constructor
  · have : IsFiniteMeasure ((volume : Measure Space3).restrict B) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact (hL2.restrict (s := B)).integrable (by norm_num)
  · let g := transformSchwartz (sliceComponent a u.slice)
    let w : Space3 → ℝ := if a = sc then momentumWeight else positionWeight
    have hw : Measurable w := by
      by_cases ha : a = sc
      · simpa [w, ha] using measurable_momentumWeight
      · simpa [w, ha] using measurable_positionWeight
    have hEq (k : Space3) : whiteTestSpectrum c.hbar u k a = fieldScale c.hbar * (w k : ℂ) * g k := by
      rw [whiteTestSpectrum, fourierSlice_component]
      by_cases ha : a = sc <;> simp [w, ha, g]
    have hMeas : Measurable (fun k => whiteTestSpectrum c.hbar u k a) := by
      simp_rw [hEq]
      exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hw)).mul
        g.continuous.measurable
    have hMajor : Integrable (fun k : Space3 => ‖fieldScale c.hbar‖ * ((1 + ‖k‖) * ‖g k‖)) := by
      have hi := (g.integrable.norm.add (g.integrable_pow_mul volume 1)).const_mul ‖fieldScale c.hbar‖
      simpa only [Pi.add_apply, add_mul, one_mul, pow_one] using hi
    refine hMajor.integrableOn.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (s := Bᶜ) (μ := volume) measurableSet_ball.compl] with k hk
    have hk' : ¬ ‖k‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hk
    have hBound : |w k| ≤ 1 + ‖k‖ := by
      by_cases ha : a = sc
      · simpa [w, ha, radialBound, hk'] using momentumWeight_le_radialBound k
      · simpa [w, ha, radialBound, hk'] using positionWeight_le_radialBound k
    rw [hEq, norm_mul, norm_mul, Complex.norm_real, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))
      (norm_nonneg _)

theorem potentialSpectrum_slice_integrable (c : Constants)
    (U V : Space3 → Component → CauchyTests) (i : SpinPair) (p : Space3) :
    Integrable (fun k => potentialSpectrum c.hbar U V i (k, p)) :=
  (whiteTestSpectrum_integrable c (U p i.2) i.1).add
    ((whiteTestSpectrum_integrable c (V p i.2) i.1).const_mul Complex.I)

/-- The derivative budget for the two omitted real potentials at each spectator. -/
def omittedDerivativeBudget (h : ℝ) (C R : ℝ) (hC : 0 ≤ C)
    (U V : Space3 → Component → CauchyTests) (i : SpinPair) (p : Space3) : ℝ :=
  2 * ‖fieldScale h‖ ^ 2 *
    (cauchySpatialBudget ((U p i.2).omitted (R := R) hC) i.1 +
      cauchySpatialBudget ((V p i.2).omitted (R := R) hC) i.1)

private theorem potentialSpectrum_slice_bound (c : Constants)
    (U V : Space3 → Component → CauchyTests) (i : SpinPair) (p : Space3) :
    let f := fun k => potentialSpectrum c.hbar U V i (k, p)
    MemLp f 2 volume ∧
      (∫ k, ‖f k‖ ^ 2) ≤ 2 * ‖fieldScale c.hbar‖ ^ 2 *
        (cauchySpatialBudget (U p i.2) i.1 + cauchySpatialBudget (V p i.2) i.1) := by
  let u := fun k => whiteTestSpectrum c.hbar (U p i.2) k i.1
  let v := fun k => whiteTestSpectrum c.hbar (V p i.2) k i.1
  have hu := whiteCauchy_memLp c (U p i.2) i.1
  have hv := whiteCauchy_memLp c (V p i.2) i.1
  have hF : MemLp (fun k => u k + Complex.I * v k) 2 volume := hu.add (hv.const_mul _)
  refine ⟨hF, ?_⟩
  have hSq {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
      Integrable (fun k => ‖f k‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hPoint (k : Space3) : ‖u k + Complex.I * v k‖ ^ 2 ≤ 2 * (‖u k‖ ^ 2 + ‖v k‖ ^ 2) := by
    calc
      _ ≤ (‖u k‖ + ‖v k‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) _
        simpa only [norm_mul, Complex.norm_I, one_mul] using norm_add_le (u k) (Complex.I * v k)
      _ ≤ _ := by nlinarith [sq_nonneg (‖u k‖ - ‖v k‖)]
  change (∫ k, ‖u k + Complex.I * v k‖ ^ 2) ≤ _
  refine (integral_mono (hSq hF) (((hSq hu).add (hSq hv)).const_mul 2) hPoint).trans ?_
  simp only [integral_const_mul, Pi.add_apply]
  rw [integral_add (hSq hu) (hSq hv)]
  have hb := add_le_add (whiteTestSpectrum_sq_le_derivatives c.hbar (U p i.2) i.1)
    (whiteTestSpectrum_sq_le_derivatives c.hbar (V p i.2) i.1)
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

private theorem spectator_budget_memLp (c : Constants) {C R : ℝ} (hC : 0 ≤ C)
    (U V : Space3 → Component → CauchyTests) (i : SpinPair)
    (hM : Measurable (potentialSpectrum c.hbar (fun p j => (U p j).omitted (R := R) hC)
      (fun p j => (V p j).omitted (R := R) hC) i))
    (hBudget : Integrable (omittedDerivativeBudget c.hbar C R hC U V i)) :
    let D := potentialSpectrum c.hbar (fun p j => (U p j).omitted (R := R) hC)
      (fun p j => (V p j).omitted (R := R) hC) i
    MemLp D 2 volume ∧
      (∫ q, ‖D q‖ ^ 2) ≤ ∫ p, omittedDerivativeBudget c.hbar C R hC U V i p := by
  let U₀ := fun p j => (U p j).omitted (R := R) hC
  let V₀ := fun p j => (V p j).omitted (R := R) hC
  let D := potentialSpectrum c.hbar U₀ V₀ i
  let B := omittedDerivativeBudget c.hbar C R hC U V i
  have hFiber (p : Space3) : Integrable (fun k => ‖D (k, p)‖ ^ 2) ∧
      (∫ k, ‖D (k, p)‖ ^ 2) ≤ B p := by
    obtain ⟨hLp, hle⟩ := potentialSpectrum_slice_bound c U₀ V₀ i p
    exact ⟨(memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp, hle⟩
  have hM₀ : Measurable (fun q => ‖D q‖ ^ 2) := hM.norm.pow_const _
  have hOuterM : Measurable (fun p => ∫ k, ‖D (k, p)‖ ^ 2) :=
    (hM₀.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hOuter : Integrable (fun p => ∫ k, ‖D (k, p)‖ ^ 2) :=
    hBudget.mono' hOuterM.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact (hFiber p).2)
  have hInt : Integrable (fun q => ‖D q‖ ^ 2) := by
    apply (integrable_prod_iff' (f := fun q => ‖D q‖ ^ 2) hM₀.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun p => (hFiber p).1, ?_⟩
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hOuter
  refine ⟨(memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr hInt, ?_⟩
  exact (integral_prod_symm _ hInt).le.trans
    (integral_mono hOuter hBudget fun p => (hFiber p).2)

/-- The cutoff error in the first surviving position is bounded by the
spectator integral of the scalar (L^1,L^2) and tensor (H^4) budgets.
Measurability is joint in the two momenta. -/
theorem omittedPotentialPosition_sq_le_derivatives (c : Constants) {C R : ℝ} (hC : 0 ≤ C)
    (U V : Space3 → Component → CauchyTests)
    (hM : ∀ i, Measurable (potentialSpectrum c.hbar (fun p j => (U p j).omitted (R := R) hC)
      (fun p j => (V p j).omitted (R := R) hC) i))
    (hBudget : ∀ i, Integrable (omittedDerivativeBudget c.hbar C R hC U V i)) :
    (∑ i, ∫ q, ‖omittedPotentialPosition c.hbar C R hC U V i q‖ ^ 2) ≤
      ∑ i, ∫ p, omittedDerivativeBudget c.hbar C R hC U V i p := by
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hLp, hbound⟩ := spectator_budget_memLp c hC U V i (hM i) (hBudget i)
  have hL1 := ae_of_all (volume : Measure Space3) (potentialSpectrum_slice_integrable c
    (fun p j => (U p j).omitted (R := R) hC)
    (fun p j => (V p j).omitted (R := R) hC) i)
  exact (partialPosition_mem_and_sq (hM i) hLp hL1).2.le.trans hbound

/-- Bound the actual first-slot shear leakage by the spectator-integrated
derivative budget. The two jointly measurable symbols are the uncut and
omitted potential spectra. For the witnesses constructed from a jointly
measurable representative, the uncut condition follows from the
pointwise spectrum identity. -/
theorem contractedShell_sq_le_derivatives {c : Constants} (A : Shear c) (b : WhiteBasis)
    (x : realFrameSpace) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    {region : Set Space3} (hregion : tsupport (TerminalShellCut.shellCut C R) ⊆ region)
    (U V : Space3 → Component → CauchyTests)
    (hUncut : ∀ i, screenFirst (contractedMomentum A x) i =ᵐ[volume]
      potentialSpectrum c.hbar U V i)
    (hUncutMeas : ∀ i, Measurable (potentialSpectrum c.hbar U V i))
    (hOmittedMeas : ∀ i, Measurable (potentialSpectrum c.hbar (fun p j => (U p j).omitted (R := R) hC)
      (fun p j => (V p j).omitted (R := R) hC) i))
    (hBudget : ∀ i, Integrable (omittedDerivativeBudget c.hbar C R hC U V i)) :
    ‖map2 (complement (multiplicationSpace c region).starProjection) (ContinuousLinearMap.id ℝ realFrameSpace)
      (shearKernel A b x)‖ ^ 2 ≤ ∑ i, ∫ p, omittedDerivativeBudget c.hbar C R hC U V i p := by
  let G := potentialSpectrum c.hbar (fun p j => (U p j).cut hC hR) (fun p j => (V p j).cut hC hR)
  let D := potentialSpectrum c.hbar (fun p j => (U p j).omitted (R := R) hC)
    (fun p j => (V p j).omitted (R := R) hC)
  have hG (i : SpinPair) : Measurable (G i) := by
    have hEq : potentialSpectrum c.hbar U V i - G i = D i :=
      potentialSpectrum_sub_cut c.hbar hC hR U V i
    have hCut : potentialSpectrum c.hbar U V i - D i = G i := by rw [← hEq, sub_sub_cancel]
    rw [← hCut]
    exact (hUncutMeas i).sub (hOmittedMeas i)
  have hD (i : SpinPair) : MemLp (D i) 2 volume :=
    (spectator_budget_memLp c hC U V i (hOmittedMeas i) (hBudget i)).1
  have hL1 (i : SpinPair) : ∀ᵐ p ∂volume, Integrable (fun k => D i (k, p)) :=
    ae_of_all _ (potentialSpectrum_slice_integrable c _ _ i)
  exact (contractedShell_le_of_potentials A b x hC hR hregion U V hUncut hG hD hL1).trans
    (omittedPotentialPosition_sq_le_derivatives c hC U V hOmittedMeas hBudget)

end QG.Scalar.Evaporation.TerminalContractedPotentials
