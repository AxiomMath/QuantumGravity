import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorAxis
import QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorLocalProfiles
import QG.Scalar.Laboratory.Controls.ScoreAmplitude

/-! Compact, real scalar Cauchy data for the normalized precursor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff ENNReal InnerProductSpace SchwartzMap Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null
open QG.Boson QG.Boson.Labels QG.Scalar.Geometry QG.Scalar.Laboratory

namespace QG.Scalar.Binding.ReceiptPrecursorCompact

open ReceiptPrecursorAxis PressureExteriorLocalProfiles
open private unitCutoff unitCutoffSchwartz unitCutoff_zero scaleSchwartz
  scaledProfile_apply cutError cutError_apply
  cutError_continuousSeminorm_rapid decayEnvelope decayEnvelope_nonneg decayEnvelope_memLp
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorLocalProfiles

private theorem axis_scalar_zero_of_not_mem (H : Harmonics) {η : ℝ} (hη : 0 < η)
    {k : Space3} (hk : ¬ (η < ‖k‖ ∧ ‖k‖ < 2 * η)) : axis H hη k sc = 0 := by
  have hz : k ∉ Function.support (axis H hη) := by rw [axis_support H hη]; exact hk
  have h := Function.notMem_support.mp hz
  exact congrFun h sc

private def symbol (c : Constants) (H : Harmonics) (s : ℝ) (k : Space3) : ℂ :=
  ((Real.sqrt (2 * c.hbar) * ‖k‖ ^ s : ℝ) : ℂ) * axis H one_pos k sc

private theorem symbol_smooth (c : Constants) (H : Harmonics) (s : ℝ) :
    ContDiff ℝ ∞ (symbol c H s) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k = 0
  · subst k
    have hlocal : symbol c H s =ᶠ[𝓝 (0 : Space3)] (fun _ => 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) (one_pos : (0 : ℝ) < 1)] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      simp [symbol, axis_scalar_zero_of_not_mem H one_pos (fun h => (not_lt_of_ge hy.le) h.1)]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hlocal
  · have hn : ContDiffAt ℝ ∞ (fun y : Space3 => Real.sqrt (2 * c.hbar) * ‖y‖ ^ s) k :=
      contDiffAt_const.mul ((contDiffAt_norm ℝ hk).rpow_const_of_ne (norm_ne_zero_iff.mpr hk))
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k hn).mul (axis_smooth H one_pos sc).contDiffAt

private theorem symbol_compact (c : Constants) (H : Harmonics) (s : ℝ) :
    HasCompactSupport (symbol c H s) := by
  apply (isCompact_closedBall (0 : Space3) 2).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro k hk
  have h : 1 < ‖k‖ ∧ ‖k‖ < 2 * (1 : ℝ) := by
    by_contra hn
    exact hk (by simp [symbol, axis_scalar_zero_of_not_mem H one_pos hn])
  simpa only [Metric.mem_closedBall, dist_zero_right, mul_one] using h.2.le

private def symbolSchwartz (c : Constants) (H : Harmonics) (s : ℝ) : 𝓢(Space3, ℂ) :=
  (symbol_compact c H s).toSchwartzMap (symbol_smooth c H s)

private theorem symbol_reality (c : Constants) (H : Harmonics) (s : ℝ) (k : Space3) :
    conj (symbolSchwartz c H s (-k)) = symbolSchwartz c H s k := by
  change conj (symbol c H s (-k)) = symbol c H s k
  simp [symbol, axis_scalar]

private def baseDatum (c : Constants) (H : Harmonics) (s : ℝ) : Test :=
  (transformSchwartz_preimage (symbolSchwartz c H s) (symbol_reality c H s)).choose

private theorem baseDatum_transform (c : Constants) (H : Harmonics) (s : ℝ) (k : Space3) :
    transform (baseDatum c H s) k = symbol c H s k := by
  rw [← transformSchwartz_apply]
  exact congrFun (congrArg DFunLike.coe (transformSchwartz_preimage
    (symbolSchwartz c H s) (symbol_reality c H s)).choose_spec) k

private def scaledDatum {η : ℝ} (hη : 0 < η) (d : ℕ) (g : Test) : Test :=
  η ^ d • scaleSchwartz η hη.ne' g

private theorem scaledDatum_apply {η : ℝ} (hη : 0 < η) (d : ℕ) (g : Test) (y : Space3) :
    scaledDatum hη d g y = η ^ d * g (η • y) := rfl

private theorem transform_real_mul (a : ℝ) (f : Function3) (k : Space3) :
    transform (fun y => a * f y) k = (a : ℂ) * transform f k := by
  unfold transform
  simp_rw [Complex.ofReal_mul, mul_left_comm _ (a : ℂ), integral_const_mul]
  exact mul_left_comm _ _ _

private theorem transform_scaledDatum {η : ℝ} (hη : 0 < η) (d : ℕ) (g : Test) (k : Space3) :
    transform (scaledDatum hη d g) k = ((η ^ d / η ^ 3 : ℝ) : ℂ) * transform g (η⁻¹ • k) := by
  change transform (fun y => η ^ d * g (η • y)) k = _
  rw [transform_real_mul, scoreTransform_comp_smul hη, Complex.ofReal_div, div_eq_mul_inv,
    Complex.ofReal_inv]
  ring

private theorem axis_comoving (H : Harmonics) {η : ℝ} (hη : 0 < η) (k : Space3) :
    axis H one_pos (η⁻¹ • k) sc = ((η * Real.sqrt η : ℝ) : ℂ) * axis H hη k sc := by
  have h := congrFun (congrFun (axis_rescale H hη) (η⁻¹ • k)) sc
  have hp : η ^ (3 / 2 : ℝ) = η * Real.sqrt η := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hη, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  simpa [dilate, hp, smul_smul, hη.ne'] using h.symm

private theorem transform_zero (k : Space3) : transform (⇑(0 : Test)) k = 0 := by
  simp [transform]

private theorem uncut_scalar (c : Constants) (H : Harmonics) {η : ℝ} (hη : 0 < η)
    (k : Space3) :
    amplitude c.hbar ((0, scaledDatum hη 1 (baseDatum c H (-1 / 2))), 0) k sc = axis H hη k sc ∧
    amplitude c.hbar (0, (0, scaledDatum hη 2 (baseDatum c H (1 / 2)))) k sc =
      Complex.I * axis H hη k sc := by
  change amplitude c.hbar ((0, _), (0, (0 : Test))) k sc = _ ∧
    amplitude c.hbar ((0, (0 : Test)), (0, _)) k sc = _
  simp only [scalarCauchyAmplitude c.hbar c.quantum, transform_zero, mul_zero, add_zero, zero_add]
  by_cases hk : k = 0
  · subst k
    simp [axis_scalar]
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have ha : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hs : (Real.sqrt η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hη).ne'
  have ht : (Real.sqrt ‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'
  have hh : (Real.sqrt (2 * c.hbar) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos two_pos c.quantum)).ne'
  have hsq : (Real.sqrt η : ℂ) ^ 2 = (η : ℂ) := by exact_mod_cast Real.sq_sqrt hη.le
  have hnorm : ‖η⁻¹ • k‖ = η⁻¹ * ‖k‖ := by simp [norm_smul, abs_of_pos hη]
  have hr : Real.sqrt ‖η⁻¹ • k‖ = (Real.sqrt η)⁻¹ * Real.sqrt ‖k‖ := by
    rw [hnorm, Real.sqrt_mul (inv_nonneg.mpr hη.le), Real.sqrt_inv]
  have hr' : ‖η⁻¹ • k‖ ^ (-1 / 2 : ℝ) = ((Real.sqrt η)⁻¹ * Real.sqrt ‖k‖)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow, hr]
  simp only [transform_scaledDatum, baseDatum_transform, symbol, axis_comoving H hη, pow_one,
    hr', ← Real.sqrt_eq_rpow, hr, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_inv]
  constructor <;> field_simp
  rw [hsq]

private def centeredMask {A : ℝ} (hA : 0 < A) : Test :=
  scaleSchwartz A⁻¹ (inv_ne_zero hA.ne') unitCutoffSchwartz

private def centeredCut {A : ℝ} (hA : 0 < A) (g : Test) : Test :=
  SchwartzMap.smulLeftCLM ℝ (⇑(centeredMask hA)) g

private theorem centeredCut_apply {A : ℝ} (hA : 0 < A) (g : Test) (y : Space3) :
    centeredCut hA g y = unitCutoff (A⁻¹ • y) * g y :=
  SchwartzMap.smulLeftCLM_apply_apply (centeredMask hA).hasTemperateGrowth _ _

private theorem transform_translate_norm (f : Function3) (x k : Space3) :
    ‖transform (fun y => f (y + x)) k‖ = ‖transform f k‖ := by
  let G (y : Space3) := Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (f y : ℂ)
  have h (y : Space3) : Complex.exp (-Complex.I * (⟪k, y⟫_ℝ : ℂ)) * (f (y + x) : ℂ) =
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * G (y + x) := by
    dsimp [G]
    rw [← mul_assoc, ← Complex.exp_add, inner_add_right]
    push_cast
    congr 2
    ring
  unfold transform
  simp_rw [h, integral_const_mul]
  rw [integral_add_right_eq_self G x]
  simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, G]

/-- Translation changes the angular Fourier transform by a unit-modulus phase,
so the exterior profile estimate at unit scale gives the centered bound. -/
private theorem centered_error_rapid (g : Test) (m M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, ∀ hA : 0 < A, 4 ≤ A → ∀ k : Space3,
      (1 + ‖k‖) ^ m * ‖transform (g - centeredCut hA g : Test) k‖ ≤ C / (1 + A) ^ M := by
  let t := Finset.Iic (m, (0 : ℕ))
  let q := t.sup (fun i => SchwartzMap.seminorm ℝ (E := Space3) (F := ℂ) i.1 i.2)
  have hq : Continuous q := Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm i
  let p := q.comp transformSchwartz.toLinearMap
  obtain ⟨C, hC, hrapid⟩ := cutError_continuousSeminorm_rapid g 0 0 M p
    (hq.comp transformSchwartz.continuous)
  refine ⟨2 ^ m * C, by positivity, fun A hA hA' k => ?_⟩
  obtain ⟨x, hx⟩ := exists_norm_eq Space3 hA.le
  have hxpos : 0 < ‖x‖ := hx.symm ▸ hA
  let f := cutError 1 one_pos 0 x hxpos g
  have ht : ⇑(g - centeredCut hA g : Test) = fun y => f (y + x) := by
    funext y
    simp [f, cutError_apply, localMask_apply, scaledProfile_apply, hx, centeredCut_apply, sub_mul]
  rw [ht, transform_translate_norm]
  calc
    _ ≤ (2 : ℝ) ^ m * q (transformSchwartz f) := by
      simpa only [q, t, norm_iteratedFDeriv_zero, transformSchwartz_apply] using
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, 0))
          le_rfl le_rfl (transformSchwartz f) k
    _ ≤ _ := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [f, p, Seminorm.comp_apply, ContinuousLinearMap.coe_coe, pow_zero, one_mul, hx]
        using hrapid 1 one_pos le_rfl x hxpos (hx.symm ▸ hA')

/-- The aperture in coordinates comoving with the precursor annulus. -/
def aperture (θ R : ℝ) : ℝ := θ * R ^ (1 / 5 : ℝ)

private theorem aperture_pos {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) : 0 < aperture θ R :=
  mul_pos hθ (Real.rpow_pos_of_pos hR _)

private theorem length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

private theorem aperture_eq (c : Constants) (θ : ℝ) {R : ℝ} (hR : 0 < R) :
    aperture θ R = lowerEdge c R * (θ * R * c.length) := by
  have hr : R ^ (-(4 / 5) : ℝ) * R = R ^ (1 / 5 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one R]
    rw [← Real.rpow_add hR]
    norm_num
  unfold aperture lowerEdge
  rw [← hr]
  field_simp [(length_pos c).ne']

/-- Real position and momentum data for the two compact scalar quadratures. -/
def positionData (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) : Test :=
  scaledDatum (lowerEdge_pos c hR) 1 (centeredCut (aperture_pos hθ hR) (baseDatum c H (-1 / 2)))

/-- The momentum quadrature uses the extra factor of the annulus scale. -/
def momentumData (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) : Test :=
  scaledDatum (lowerEdge_pos c hR) 2 (centeredCut (aperture_pos hθ hR) (baseDatum c H (1 / 2)))

/-- Position-only compact Cauchy label. -/
def positionLabel (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) : Label :=
  ((0, positionData c H hθ hR), 0)

/-- Momentum-only compact Cauchy label. -/
def momentumLabel (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) : Label :=
  (0, (0, momentumData c H hθ hR))

private theorem physical_support (c : Constants) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (d : ℕ) (g : Test) :
    tsupport (⇑(scaledDatum (lowerEdge_pos c hR) d (centeredCut (aperture_pos hθ hR) g))) ⊆
      Metric.closedBall (0 : Space3) (θ * R * c.length / 2) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  by_contra hb
  have hb' : θ * R * c.length / 2 ≤ ‖y‖ :=
    (lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hb)).le
  let η := lowerEdge c R
  have he : 1 / 2 ≤ ‖(aperture θ R)⁻¹ • (η • y)‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (aperture_pos hθ hR).le),
      Real.norm_of_nonneg (lowerEdge_pos c hR).le, ← div_eq_inv_mul,
      le_div_iff₀ (aperture_pos hθ hR), aperture_eq c θ hR]
    have := mul_le_mul_of_nonneg_left hb' (lowerEdge_pos c hR).le
    change η * (θ * R * c.length / 2) ≤ η * ‖y‖ at this
    linarith only [this]
  exact hy (by rw [scaledDatum_apply, centeredCut_apply, unitCutoff_zero he, zero_mul, mul_zero])

/-- Both real Cauchy data are supported strictly inside the requested
aperture, with a common closed support bound at half its radius. -/
theorem data_support (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    tsupport (⇑(positionData c H hθ hR)) ⊆ Metric.closedBall (0 : Space3) (θ * R * c.length / 2) ∧
    tsupport (⇑(momentumData c H hθ hR)) ⊆ Metric.closedBall (0 : Space3) (θ * R * c.length / 2) :=
  ⟨physical_support c hθ hR _ _, physical_support c hθ hR _ _⟩

/-- The two spatial Cauchy tests have compact support. -/
theorem data_compact (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    HasCompactSupport (⇑(positionData c H hθ hR)) ∧ HasCompactSupport (⇑(momentumData c H hθ hR)) := by
  obtain ⟨hQ, hP⟩ := data_support c H hθ hR
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hQ,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hP⟩

private theorem rpow_one_fifth_pow_five {R : ℝ} (hR : 0 ≤ R) :
    (R ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = R := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR]
  norm_num

private theorem aperture_large {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hlarge : (4 / θ) ^ 5 ≤ R) : 4 ≤ aperture θ R := by
  have h : (4 / θ) ^ (5 : ℕ) ≤ (R ^ (1 / 5 : ℝ)) ^ (5 : ℕ) := by
    rwa [rpow_one_fifth_pow_five hR.le]
  have h' : 4 / θ ≤ R ^ (1 / 5 : ℝ) := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
  rw [div_le_iff₀ hθ, mul_comm] at h'
  exact h'

private theorem transform_scaled_error {η A : ℝ} (hη : 0 < η) (hA : 0 < A)
    (d : ℕ) (g : Test) (k : Space3) :
    transform (scaledDatum hη d g) k - transform (scaledDatum hη d (centeredCut hA g)) k =
      ((η ^ d / η ^ 3 : ℝ) : ℂ) * transform (g - centeredCut hA g : Test) (η⁻¹ • k) := by
  rw [transform_scaledDatum, transform_scaledDatum, ← mul_sub]
  simp only [← transformSchwartz_apply, map_sub, sub_apply]

private theorem physical_fourier_rapid (c : Constants) {θ : ℝ} (hθ : 0 < θ)
    (g : Test) (d m j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R → ∀ k : Space3,
      let η := lowerEdge_pos c hR
      let A := aperture_pos hθ hR
      (1 + ‖k‖) ^ m * ‖transform (scaledDatum η d g) k -
        transform (scaledDatum η d (centeredCut A g)) k‖ ≤ C / R ^ j := by
  let M := 5 * (j + 3)
  let L := c.length
  let S := max 1 L⁻¹
  have hL : 0 < L := length_pos c
  have hS : 1 ≤ S := le_max_left _ _
  obtain ⟨C, hC, hrapid⟩ := centered_error_rapid g m M
  refine ⟨S ^ (m + d) * L ^ 3 * C / θ ^ M, by positivity, fun R hR hR' hlarge k => ?_⟩
  dsimp only
  let η := lowerEdge c R
  let A := aperture θ R
  let ξ : Space3 := η⁻¹ • k
  have hη : 0 < η := lowerEdge_pos c hR
  have hA : 0 < A := aperture_pos hθ hR
  have hηS : η ≤ S := by
    have hpow : R ^ (-(4 / 5) : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR' (show (-(4 / 5) : ℝ) ≤ 0 by norm_num)
    exact (div_le_div_of_nonneg_right hpow hL.le).trans (by simp [S, L])
  have hinv : η⁻¹ ≤ L * R := by
    rw [show η⁻¹ = L * R ^ (4 / 5 : ℝ) by
      dsimp [η, L, lowerEdge]
      rw [Real.rpow_neg hR.le, inv_div, div_inv_eq_mul]]
    exact mul_le_mul_of_nonneg_left (by
      simpa using Real.rpow_le_rpow_of_exponent_le hR' (show (4 / 5 : ℝ) ≤ 1 by norm_num)) hL.le
  have hk : k = η • ξ := by simp [ξ, smul_smul, hη.ne']
  have hpoly : 1 + ‖k‖ ≤ S * (1 + ‖ξ‖) := by
    conv_lhs => rw [hk]
    rw [norm_smul, Real.norm_of_nonneg hη.le, mul_add, mul_one]
    exact add_le_add hS (mul_le_mul_of_nonneg_right hηS (norm_nonneg _))
  have hfactor : η ^ d / η ^ 3 ≤ S ^ d * (L * R) ^ 3 := by
    rw [div_eq_mul_inv, ← inv_pow]
    gcongr
  have hden : θ ^ M * R ^ (j + 3) ≤ (1 + A) ^ M := by
    have hpow : (R ^ (1 / 5 : ℝ)) ^ M = R ^ (j + 3) := by
      rw [show M = 5 * (j + 3) from rfl, pow_mul, rpow_one_fifth_pow_five hR.le]
    rw [← hpow, ← mul_pow]
    exact pow_le_pow_left₀ hA.le (by linarith) _
  rw [transform_scaled_error, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (pow_nonneg hη.le _) (pow_nonneg hη.le _))]
  change (1 + ‖k‖) ^ m * (η ^ d / η ^ 3 * ‖transform (g - centeredCut hA g : Test) ξ‖) ≤ _
  calc
    _ ≤ (S * (1 + ‖ξ‖)) ^ m * (S ^ d * (L * R) ^ 3 * ‖transform (g - centeredCut hA g : Test) ξ‖) := by
      gcongr
    _ = S ^ (m + d) * (L * R) ^ 3 *
        ((1 + ‖ξ‖) ^ m * ‖transform (g - centeredCut hA g : Test) ξ‖) := by
      rw [mul_pow, pow_add]; ring
    _ ≤ S ^ (m + d) * (L * R) ^ 3 * (C / (1 + A) ^ M) :=
      mul_le_mul_of_nonneg_left (hrapid A hA (aperture_large hθ hR hlarge) ξ) (by positivity)
    _ ≤ _ := by
      have hco : C / (1 + A) ^ M ≤ C / (θ ^ M * R ^ (j + 3)) :=
        div_le_div_of_nonneg_left hC (by positivity) hden
      refine (mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ S ^ (m + d) * (L * R) ^ 3)).trans_eq ?_
      rw [mul_pow, pow_add R j 3]
      field_simp

/-- Compact position error, measured against the actual dated precursor axis. -/
def positionError (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (k : Space3) : ℂ :=
  datedAxis c H hR k sc - amplitude c.hbar (positionLabel c H hθ hR) k sc

/-- Compact momentum error, measured against the imaginary quadrature of the
same dated precursor axis. -/
def momentumError (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (k : Space3) : ℂ :=
  Complex.I * datedAxis c H hR k sc - amplitude c.hbar (momentumLabel c H hθ hR) k sc

private theorem positionError_eq (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ)
    (hR : 0 < R) (k : Space3) :
    positionError c H hθ hR k = (Real.sqrt (2 * c.hbar) : ℂ)⁻¹ * (Real.sqrt ‖k‖ : ℂ) *
      (transform (scaledDatum (lowerEdge_pos c hR) 1 (baseDatum c H (-1 / 2))) k -
        transform (positionData c H hθ hR) k) := by
  unfold positionError datedAxis positionLabel
  rw [← (uncut_scalar c H (lowerEdge_pos c hR) k).1]
  change amplitude c.hbar ((0, _), (0, (0 : Test))) k sc -
    amplitude c.hbar ((0, _), (0, (0 : Test))) k sc = _
  simp only [scalarCauchyAmplitude c.hbar c.quantum, transform_zero, mul_zero, add_zero]
  ring

private theorem momentumError_eq (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ)
    (hR : 0 < R) (k : Space3) :
    momentumError c H hθ hR k =
      (Real.sqrt (2 * c.hbar) : ℂ)⁻¹ * Complex.I * (Real.sqrt ‖k‖ : ℂ)⁻¹ *
      (transform (scaledDatum (lowerEdge_pos c hR) 2 (baseDatum c H (1 / 2))) k -
        transform (momentumData c H hθ hR) k) := by
  unfold momentumError datedAxis momentumLabel
  rw [← (uncut_scalar c H (lowerEdge_pos c hR) k).2]
  change amplitude c.hbar ((0, (0 : Test)), (0, _)) k sc -
    amplitude c.hbar ((0, (0 : Test)), (0, _)) k sc = _
  simp only [scalarCauchyAmplitude c.hbar c.quantum, transform_zero, mul_zero, zero_add]
  ring

/-- The optional inverse half-energy weight uses totalized inverse at zero. -/
def infraredWeight (inverseHalf : Bool) (k : Space3) : ℝ :=
  if inverseHalf then (Real.sqrt ‖k‖)⁻¹ else 1

private theorem weighted_error_bound {m : ℕ} {C : ℝ} {k : Space3} {w a : ℝ}
    {z b : ℂ} (hw : |w| ≤ (1 + ‖k‖) ^ m) (ha : |a| ≤ (1 + ‖k‖) * (1 + ‖k‖⁻¹))
    (hz : (1 + ‖k‖) ^ (m + 3) * ‖z‖ ≤ C) :
    ‖(w : ℂ) * b * (a : ℂ) * z‖ ≤ (‖b‖ * C) * ‖decayEnvelope k‖ := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_of_nonneg (decayEnvelope_nonneg k)]
  calc
    _ ≤ ((1 + ‖k‖) ^ m * ‖b‖ * ((1 + ‖k‖) * (1 + ‖k‖⁻¹))) * ‖z‖ := by gcongr
    _ = ‖b‖ * ((1 + ‖k‖) ^ (m + 3) * ‖z‖) * decayEnvelope k := by
      unfold decayEnvelope
      rw [pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
      (decayEnvelope_nonneg k)

private theorem infraredWeight_measurable (inverseHalf : Bool) : Measurable (infraredWeight inverseHalf) := by
  cases inverseHalf <;> (unfold infraredWeight; fun_prop)

private theorem weighted_error_l2 {e : Space3 → ℂ} (he : Measurable e) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ k, ‖e k‖ ≤ A * ‖decayEnvelope k‖) :
    MemLp e 2 volume ∧ eLpNorm e 2 volume ≤
      ENNReal.ofReal (A * (eLpNorm decayEnvelope 2 volume).toReal) := by
  have h : ∀ᵐ k ∂(volume : Measure Space3), ‖e k‖ ≤ A * ‖decayEnvelope k‖ :=
    Eventually.of_forall hb
  refine ⟨MemLp.of_le_mul decayEnvelope_memLp he.aestronglyMeasurable h, ?_⟩
  calc
    _ ≤ ENNReal.ofReal A * eLpNorm decayEnvelope 2 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul he.aestronglyMeasurable h 2
    _ = _ := by rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal decayEnvelope_memLp.eLpNorm_ne_top]

/-- In physical momentum coordinates, both compact quadratures converge
rapidly in every polynomially weighted Lebesgue `L²` norm. The same estimate
allows one additional inverse half-energy. The constant depends only on
`c`, `H`, the fixed aperture fraction, polynomial degree and decay order,
and is uniform over all indicated `R` and all measurable weights under the
pointwise majorant. -/
theorem weighted_errors_rapid (c : Constants) (H : Harmonics) {θ : ℝ} (hθ : 0 < θ) (m j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      ∀ w : Space3 → ℝ, Measurable w → (∀ k, |w k| ≤ (1 + ‖k‖) ^ m) →
      ∀ inverseHalf : Bool,
        let eQ := fun k => (w k * infraredWeight inverseHalf k : ℝ) • positionError c H hθ hR k
        let eP := fun k => (w k * infraredWeight inverseHalf k : ℝ) • momentumError c H hθ hR k
        (MemLp eQ 2 volume ∧ eLpNorm eQ 2 volume ≤ ENNReal.ofReal (C / R ^ j)) ∧
        (MemLp eP 2 volume ∧ eLpNorm eP 2 volume ≤ ENNReal.ofReal (C / R ^ j)) := by
  obtain ⟨CQ, hCQ, hQ⟩ := physical_fourier_rapid c hθ (baseDatum c H (-1 / 2)) 1 (m + 3) j
  obtain ⟨CP, hCP, hP⟩ := physical_fourier_rapid c hθ (baseDatum c H (1 / 2)) 2 (m + 3) j
  let B : ℂ := (Real.sqrt (2 * c.hbar) : ℂ)⁻¹
  let L := (eLpNorm decayEnvelope 2 volume).toReal
  let C := max CQ CP
  have hC : 0 ≤ C := hCQ.trans (le_max_left _ _)
  refine ⟨‖B‖ * C * L, by positivity, fun R hR hR' hlarge w hw hwb inverseHalf => ?_⟩
  let eQ := fun k => (w k * infraredWeight inverseHalf k : ℝ) • positionError c H hθ hR k
  let eP := fun k => (w k * infraredWeight inverseHalf k : ℝ) • momentumError c H hθ hR k
  have hwI : Measurable (fun k => infraredWeight inverseHalf k) := infraredWeight_measurable inverseHalf
  have hmeasQ : Measurable eQ := by
    dsimp [eQ]
    simp_rw [positionError_eq, ← transformSchwartz_apply]
    fun_prop
  have hmeasP : Measurable eP := by
    dsimp [eP]
    simp_rw [momentumError_eq, ← transformSchwartz_apply]
    fun_prop
  let A := ‖B‖ * (C / R ^ j)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA' : A * L = (‖B‖ * C * L) / R ^ j := by dsimp [A]; ring
  change (MemLp eQ 2 volume ∧ _) ∧ (MemLp eP 2 volume ∧ _)
  rw [← hA']
  constructor
  · apply weighted_error_l2 hmeasQ hA
    intro k
    let a := infraredWeight inverseHalf k * Real.sqrt ‖k‖
    have ha : |a| ≤ (1 + ‖k‖) * (1 + ‖k‖⁻¹) := by
      have h := cauchyWeights_control k
      cases inverseHalf
      · simpa [a, infraredWeight] using h.1
      · simpa [a, infraredWeight] using h.2.2.1
    have hz := (hQ R hR hR' hlarge k).trans
      (div_le_div_of_nonneg_right (le_max_left CQ CP) (by positivity : 0 ≤ R ^ j))
    unfold eQ
    rw [positionError_eq]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    have hform (z : ℂ) : ((w k : ℂ) * (infraredWeight inverseHalf k : ℂ)) *
        (B * (Real.sqrt ‖k‖ : ℂ) * z) = (w k : ℂ) * B * (a : ℂ) * z := by
      simp only [a, Complex.ofReal_mul]
      ring
    rw [hform]
    exact weighted_error_bound (hwb k) ha hz
  · apply weighted_error_l2 hmeasP hA
    intro k
    let a := infraredWeight inverseHalf k * (Real.sqrt ‖k‖)⁻¹
    have ha : |a| ≤ (1 + ‖k‖) * (1 + ‖k‖⁻¹) := by
      have h := cauchyWeights_control k
      cases inverseHalf
      · simpa [a, infraredWeight] using h.2.1
      · simpa [a, infraredWeight] using h.2.2.2
    have hz := (hP R hR hR' hlarge k).trans
      (div_le_div_of_nonneg_right (le_max_right CQ CP) (by positivity : 0 ≤ R ^ j))
    unfold eP
    rw [momentumError_eq]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    have hform (z : ℂ) : ((w k : ℂ) * (infraredWeight inverseHalf k : ℂ)) *
        (B * Complex.I * (Real.sqrt ‖k‖ : ℂ)⁻¹ * z) = (w k : ℂ) * (B * Complex.I) * (a : ℂ) * z := by
      simp only [a, Complex.ofReal_mul, Complex.ofReal_inv]
      ring
    rw [hform]
    have hb := weighted_error_bound (b := B * Complex.I) (hwb k) ha hz
    simpa only [A, C, momentumData, Complex.norm_mul, Complex.norm_I, mul_one] using hb

/-- The rapid estimate with arbitrary fixed real polynomial and decay orders. -/
theorem weighted_errors_rpow_rapid (c : Constants) (H : Harmonics) {θ : ℝ} (hθ : 0 < θ)
    (m j : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      ∀ w : Space3 → ℝ, Measurable w → (∀ k, |w k| ≤ (1 + ‖k‖) ^ m) →
      ∀ inverseHalf : Bool,
        let eQ := fun k => (w k * infraredWeight inverseHalf k : ℝ) • positionError c H hθ hR k
        let eP := fun k => (w k * infraredWeight inverseHalf k : ℝ) • momentumError c H hθ hR k
        (MemLp eQ 2 volume ∧ eLpNorm eQ 2 volume ≤ ENNReal.ofReal (C / R ^ j)) ∧
        (MemLp eP 2 volume ∧ eLpNorm eP 2 volume ≤ ENNReal.ofReal (C / R ^ j)) := by
  obtain ⟨C, hC, hbound⟩ := weighted_errors_rapid c H hθ ⌈m⌉₊ ⌈j⌉₊
  refine ⟨C, hC, fun R hR hR' hlarge w hw hwb inverseHalf => ?_⟩
  have hp (k : Space3) : |w k| ≤ (1 + ‖k‖) ^ ⌈m⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (hwb k).trans (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg k]) (Nat.le_ceil m))
  have hd : R ^ j ≤ R ^ ⌈j⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR' (Nat.le_ceil j)
  have hc := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hR _) hd)
  obtain ⟨⟨hQ, hbQ⟩, ⟨hP, hbP⟩⟩ := hbound R hR hR' hlarge w hw hp inverseHalf
  exact ⟨⟨hQ, hbQ.trans hc⟩, ⟨hP, hbP.trans hc⟩⟩

/-- The Cauchy labels carry no tensor components. -/
theorem amplitude_tensor_zero (c : Constants) (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ)
    (hR : 0 < R) (k : Space3) (i j : Axis) :
    amplitude c.hbar (positionLabel c H hθ hR) k (tt i j) = 0 ∧
    amplitude c.hbar (momentumLabel c H hθ hR) k (tt i j) = 0 := by
  have hz : transform (0 : Function3) k = 0 := transform_zero k
  simp [amplitude, positionLabel, momentumLabel, fourierSlice, tt, hz]

end QG.Scalar.Binding.ReceiptPrecursorCompact
