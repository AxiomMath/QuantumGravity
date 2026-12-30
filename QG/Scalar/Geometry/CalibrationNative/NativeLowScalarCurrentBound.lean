import QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
import QG.Scalar.Geometry.Normalization.RecenterFirstLeg

/-! Uniform physical test bounds on the retained part of a low scalar direction. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol Dirichlet
open private momentumSpectrum gradientSpectrum from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private scalar_momentum_spectrum scalar_gradient_spectrum realInverseAngular_symmetric_norm
  from QG.Scalar.Geometry.CalibrationNative.NativeScalarFourierPair
open private realInverseAngular realInverseAngular_toLp_ae from QG.Scalar.Geometry.Dirichlet.Plancherel
open private normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private smooth_amplitude from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

private theorem low_taperedEnergy_bound {q : Amp} {B : ℝ}
    (hSupport : ∀ k : Space3, B < ‖k‖ → q k = 0)
    {T : ℝ → ℝ} (hT : ∀ u, 0 ≤ T u ∧ T u ≤ 1) (k : Space3) :
    ‖toEnergy units (weightedAmp q fun p => T ‖p‖) k sc‖ ≤
      Real.sqrt (units.hbar * B) * ‖q k sc‖ := by
  by_cases hk : B < ‖k‖
  · simp [toEnergy, weightedAmp, hSupport k hk]
  · change ‖Real.sqrt (units.hbar * ‖k‖) • (T ‖k‖ • q k sc)‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (hT ‖k‖).1]
    exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_not_gt hk) units.quantum.le))
      (mul_le_of_le_one_left (norm_nonneg _) (hT ‖k‖).2)
      (mul_nonneg (hT ‖k‖).1 (norm_nonneg _)) (Real.sqrt_nonneg _)

private theorem grad_weight_norm_le (i : Axis) (k : Space3) :
    ‖spatialWeight [i] positionFourierWeight k‖ ≤ 1 := by
  have h : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
  simp only [spatialWeight, List.foldr_cons, List.foldr_nil, derivWeight,
    positionFourierWeight, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, norm_inv]
  by_cases hk : k = 0
  · simp [hk]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
    ← div_eq_mul_inv]
  apply (div_le_one (mul_pos (Real.sqrt_pos.2 (by norm_num)) (norm_pos_iff.mpr hk))).mpr
  exact (PiLp.norm_apply_le k i).trans (le_mul_of_one_le_left (norm_nonneg _) h)

private theorem momentum_weight_norm_le (k : Space3) : ‖velocityFourierWeight k‖ ≤ 1 := by
  rw [velocityFourierWeight, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ (by norm_num) (Real.sqrt_nonneg _)

private theorem inverseReal_le_normIntegral (F : Space3 → ℂ) (x : Space3) :
    |inverseReal F x| ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) * ∫ k, ‖F k‖ := by
  rw [inverseReal, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_))
    (by positivity)
  congr 1
  funext k
  rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem integral_low_amp_norm_le {q : Amp} (hq : Amplitude q)
    {B : ℝ} (hB : 0 ≤ B) (hSupport : ∀ k : Space3, B < ‖k‖ → q k = 0) :
    Integrable (fun k => ‖q k sc‖) ∧
      (∫ k, ‖q k sc‖) ≤ Real.sqrt (4 * Real.pi / 3 * B ^ 3) * normAmp q := by
  let E := closedBall (0 : Space3) B
  let g := E.indicator (fun _ => (1 : ℝ))
  have hg : MemLp g 2 volume :=
    memLp_indicator_const _ measurableSet_closedBall.nullMeasurableSet _ (.inr measure_closedBall_lt_top.ne)
  have hg₀ (k : Space3) : 0 ≤ g k := indicator_nonneg (fun _ _ => zero_le_one) _
  have heq (k : Space3) : g k * ‖q k sc‖ = ‖q k sc‖ := by
    by_cases hk : k ∈ E
    · simp [g, hk]
    · have hkn : B < ‖k‖ := by simpa [E, Metric.mem_closedBall, not_le] using hk
      simp [hSupport k hkn]
  have hI := hg.integrable_mul (hq.1 sc).norm
  change Integrable (fun k => g k * ‖q k sc‖) at hI
  simp_rw [heq] at hI
  refine ⟨hI, ?_⟩
  have hSq := integral_mul_sqBound hg (hq.1 sc).norm hg₀ (fun _ => norm_nonneg _)
  have hVol : (∫ k, g k ^ 2) = 4 * Real.pi / 3 * B ^ 3 := by
    have hs : (fun k => g k ^ 2) = g := by
      funext k
      by_cases hk : k ∈ E <;> simp [g, hk]
    rw [hs, show g = E.indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator measurableSet_closedBall, integral_const, smul_eq_mul, mul_one]
    simp only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal (by positivity)]
    ring
  simp_rw [heq, hVol] at hSq
  refine hSq.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (Real.sqrt_le_sqrt (component_sq_le sc hq)).trans_eq
    (Real.sqrt_sq (Real.sqrt_nonneg _))

/-- The physical velocity and each physical scalar gradient of a tapered
test supported below (B) have the same (B^2) bound, uniformly in space.
The input norm is the ordinary one-particle Fourier (L^2) norm. -/
theorem low_tapered_scalar_rates_bound {q : Amp} (hq : Amplitude q)
    {B : ℝ} (hB : 0 ≤ B) (hSupport : ∀ k : Space3, B < ‖k‖ → q k = 0)
    (T : ℝ → ℝ) (hT : ∀ u, 0 ≤ T u ∧ T u ≤ 1)
    (hw : SmoothEnergy (toEnergy units (weightedAmp q fun k => T ‖k‖))) :
    let w := toEnergy units (weightedAmp q fun k => T ‖k‖)
    let M := 2 * (2 * Real.pi) ^ (-3 / 2 : ℝ) * Real.sqrt (4 * Real.pi / 3) *
      Real.sqrt units.hbar * B ^ 2 * normAmp q
    (∀ x, |velocity w sc x| ≤ M) ∧
      ∀ i x, |partialD (position w sc) i x| ≤ M := by
  intro w M
  obtain ⟨hI,hPrice⟩ := integral_low_amp_norm_le hq hB hSupport
  have hNeg : Integrable (fun k => ‖q (-k) sc‖) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hI
  let C := Real.sqrt (units.hbar * B)
  have hWeighted (k : Space3) : ‖w k sc‖ ≤ C * ‖q k sc‖ :=
    low_taperedEnergy_bound hSupport hT k
  have hFourier {F : Space3 → ℂ} (hF : Integrable F) (sign : ℝ) (hsign : |sign| ≤ 1)
      (A : Space3 → ℂ) (hA : ∀ k, ‖A k‖ ≤ 1)
      (he : ∀ k, F k = A k * (w k sc + sign • realMate w k sc)) (x : Space3) :
      |inverseReal F x| ≤ M := by
    have hUpper (k : Space3) : ‖F k‖ ≤ C * (‖q k sc‖ + ‖q (-k) sc‖) := by
      rw [he, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hA k)).trans ((norm_add_le _ _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs, realMate, Complex.norm_conj, mul_add]
      exact add_le_add (hWeighted k)
        ((mul_le_of_le_one_left (norm_nonneg _) hsign).trans (hWeighted (-k)))
    refine (inverseReal_le_normIntegral F x).trans ?_
    calc
      _ ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) *
          (∫ k, C * (‖q k sc‖ + ‖q (-k) sc‖)) :=
        mul_le_mul_of_nonneg_left
          (integral_mono hF.norm ((hI.add hNeg).const_mul C) hUpper) (by positivity)
      _ = (2 * Real.pi) ^ (-3 / 2 : ℝ) * (C * (2 * ∫ k, ‖q k sc‖)) := by
        rw [integral_const_mul, integral_add hI hNeg,
          integral_neg_eq_self (fun k : Space3 => ‖q k sc‖) volume]
        ring
      _ ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) *
          (C * (2 * (Real.sqrt (4 * Real.pi / 3 * B ^ 3) * normAmp q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hPrice (by norm_num)) (Real.sqrt_nonneg _)) (by positivity)
      _ = M := by
        rw [show B ^ 3 = B ^ 2 * B by ring, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi / 3),
          Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
        dsimp [C, M]
        rw [Real.sqrt_mul units.quantum.le, show B ^ 2 = B * (Real.sqrt B * Real.sqrt B) by
          rw [Real.mul_self_sqrt hB]; ring]
        ring
  constructor
  · obtain ⟨he,hF,-⟩ := scalar_momentum_spectrum hw
    rw [he]
    exact hFourier hF (-1) (by norm_num) _ momentum_weight_norm_le (fun _ => rfl)
  · intro i x
    obtain ⟨he,hF,-⟩ := scalar_gradient_spectrum hw i
    rw [he]
    exact hFourier hF 1 (by norm_num) _ (grad_weight_norm_le i) (fun _ => rfl) x

private theorem scalar_rates_l2_bound {w : Amp} (hw : SmoothEnergy w) :
    let M := 2 * lpNorm (fun k => w k sc) 2 volume
    (MemLp (velocity w sc) 2 volume ∧ lpNorm (velocity w sc) 2 volume ≤ M) ∧
      ∀ i, MemLp (partialD (position w sc) i) 2 volume ∧
        lpNorm (partialD (position w sc) i) 2 volume ≤ M := by
  intro M
  have hw' := (smooth_amplitude hw).1 sc
  let p (k : Space3) := w k sc
  let q (k : Space3) := w (-k) sc
  have hq : MemLp q 2 volume := hw'.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hIso : lpNorm q 2 volume = lpNorm p 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hw'.aestronglyMeasurable
      (Measure.measurePreserving_neg (volume : Measure Space3)))
  have hFourier {F : Space3 → ℂ} (h₁ : Integrable F) (h₂ : MemLp F 2 volume)
      (hSym : ∀ k, conj (F (-k)) = F k) (sign : ℝ) (hsign : |sign| ≤ 1)
      (A : Space3 → ℂ) (hA : ∀ k, ‖A k‖ ≤ 1)
      (he : ∀ k, F k = A k * (w k sc + sign • realMate w k sc)) :
      MemLp (inverseReal F) 2 volume ∧ lpNorm (inverseReal F) 2 volume ≤ M := by
    let J : Lp ℝ 2 (volume : Measure Space3) := realInverseAngular (h₂.toLp F)
    have hJ : (J : Space3 → ℝ) =ᵐ[volume] inverseReal F := realInverseAngular_toLp_ae h₁ h₂
    have hJ₂ : MemLp (inverseReal F) 2 volume := (memLp_congr_ae hJ).mp (Lp.memLp J)
    refine ⟨hJ₂, ?_⟩
    rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hJ, ← Lp.norm_def]
    change ‖realInverseAngular (h₂.toLp F)‖ ≤ M
    rw [realInverseAngular_symmetric_norm h₁ h₂ hSym, Lp.norm_toLp, toReal_eLpNorm]
    have hBound : lpNorm F 2 volume ≤ lpNorm (fun k => ‖p k‖ + ‖q k‖) 2 volume := by
      refine lpNorm_mono_real (hw'.norm.add hq.norm) (fun k => ?_)
      rw [he, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hA k)).trans ((norm_add_le _ _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs, realMate, Complex.norm_conj]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg (w (-k) sc)) hsign) _
    refine hBound.trans ?_
    rw [show (fun k => ‖p k‖ + ‖q k‖) = (fun k => ‖p k‖) + (fun k => ‖q k‖) from rfl]
    refine (lpNorm_add_le hw'.norm (by norm_num)).trans_eq ?_
    rw [lpNorm_norm hw'.aestronglyMeasurable, lpNorm_norm hq.aestronglyMeasurable, hIso]
    simp only [M, p, two_mul]
  constructor
  · obtain ⟨he,h₁,h₂,hs⟩ := scalar_momentum_spectrum hw
    rw [he]
    exact hFourier h₁ h₂ hs (-1) (by norm_num) _ momentum_weight_norm_le (fun _ => rfl)
  · intro i
    obtain ⟨he,h₁,h₂,hs⟩ := scalar_gradient_spectrum hw i
    rw [he]
    exact hFourier h₁ h₂ hs 1 (by norm_num) _ (grad_weight_norm_le i) (fun _ => rfl)

/-- The same retained test has a square-root low-radius bound in physical
(L^2). It uses neither a spatial moment of the test nor of the base. -/
theorem low_tapered_scalar_rates_l2 {q : Amp} (hq : Amplitude q)
    {B : ℝ} (hSupport : ∀ k : Space3, B < ‖k‖ → q k = 0)
    (T : ℝ → ℝ) (hT : ∀ u, 0 ≤ T u ∧ T u ≤ 1)
    (hw : SmoothEnergy (toEnergy units (weightedAmp q fun k => T ‖k‖))) :
    let w := toEnergy units (weightedAmp q fun k => T ‖k‖)
    let M := 2 * Real.sqrt (units.hbar * B) * normAmp q
    (MemLp (velocity w sc) 2 volume ∧ lpNorm (velocity w sc) 2 volume ≤ M) ∧
      ∀ i, MemLp (partialD (position w sc) i) 2 volume ∧
        lpNorm (partialD (position w sc) i) 2 volume ≤ M := by
  intro w M
  let C := Real.sqrt (units.hbar * B)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hWeighted (k : Space3) : ‖w k sc‖ ≤ C * ‖q k sc‖ :=
    low_taperedEnergy_bound hSupport hT k
  have hUpper : lpNorm (fun k => w k sc) 2 volume ≤ C * normAmp q := by
    refine (lpNorm_mono_real ((hq.1 sc).norm.const_mul C) hWeighted).trans ?_
    change lpNorm (C • fun k => ‖q k sc‖) 2 volume ≤ _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC, lpNorm_norm (hq.1 sc).aestronglyMeasurable,
      ← normAmp_scalar_eq_lpNorm hq]
    exact mul_le_mul_of_nonneg_left (normAmp_scalar_part_le hq) hC
  obtain ⟨⟨hV,hVp⟩,hGrad⟩ := scalar_rates_l2_bound hw
  have hP : 2 * lpNorm (fun k => w k sc) 2 volume ≤ M := by
    rw [show M = 2 * (C * normAmp q) by simp only [M,C,mul_assoc]]
    exact mul_le_mul_of_nonneg_left hUpper (by norm_num)
  exact ⟨⟨hV,hVp.trans hP⟩, fun i => ⟨(hGrad i).1,(hGrad i).2.trans hP⟩⟩

private theorem lpNorm_of_real_sq {f : Function3} (hf : MemLp f 2 volume) :
    lpNorm f 2 volume = Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]

private theorem abs_integral_mul_le_l2 {f g : Function3} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    |∫ x, f x * g x| ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  rw [lpNorm_of_real_sq hf,lpNorm_of_real_sq hg]
  exact ((abs_integral_le_integral_abs (f := fun x => f x * g x)).trans_eq
    (by simp only [abs_mul, Real.norm_eq_abs])).trans
    (integral_mul_sqBound hf.norm hg.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))

/-- The weak scalar current pairs with the actual physical velocity and
gradient tests using their common Lebesgue (L^2) bound. -/
theorem scalar_current_pair_l2 {U P : Function3} {V G : Vector3}
    (hU : MemLp U 2 volume) (hV : ∀ i, MemLp (V i) 2 volume)
    {M : ℝ} (hP : MemLp P 2 volume ∧ lpNorm P 2 volume ≤ M)
    (hG : ∀ i, MemLp (G i) 2 volume ∧ lpNorm (G i) 2 volume ≤ M) :
    |∫ x, U x * P x + ∑ i, V i x * G i x| ≤
      M * (lpNorm U 2 volume + ∑ i, lpNorm (V i) 2 volume) := by
  have hOne : Integrable (fun x => U x * P x) := hU.integrable_mul hP.1
  have hSum (i : Axis) : Integrable (fun x => V i x * G i x) := (hV i).integrable_mul (hG i).1
  rw [integral_add hOne (integrable_finsetSum _ fun i _ => hSum i),
    integral_finsetSum _ (fun i _ => hSum i)]
  calc
    _ ≤ |∫ x, U x * P x| + ∑ i, |∫ x, V i x * G i x| :=
      (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ lpNorm U 2 volume * M + ∑ i, lpNorm (V i) 2 volume * M :=
      add_le_add ((abs_integral_mul_le_l2 hU hP.1).trans
        (mul_le_mul_of_nonneg_left hP.2 lpNorm_nonneg)) (Finset.sum_le_sum fun i _ =>
        (abs_integral_mul_le_l2 (hV i) (hG i).1).trans
          (mul_le_mul_of_nonneg_left (hG i).2 lpNorm_nonneg))
    _ = _ := by rw [← Finset.sum_mul, ← add_mul, mul_comm]

/-- The quadratic low-radius test power is available when the physical
current itself has a Lebesgue (L^1) price. -/
theorem scalar_current_pair_l1 {U P : Function3} {V G : Vector3}
    (hU : Integrable U) (hV : ∀ i, Integrable (V i))
    {M : ℝ} (hP : ∀ x, |P x| ≤ M)
    (hG : ∀ i x, |G i x| ≤ M) :
    |∫ x, U x * P x + ∑ i, V i x * G i x| ≤ M * scalarVelocityL1 U V := by
  let E (x : Space3) := M * (‖U x‖ + ∑ i, ‖V i x‖)
  have hInt : Integrable E := (hU.norm.add (integrable_finsetSum _ fun i _ => (hV i).norm)).const_mul M
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hInt (.of_forall fun x => ?_)).trans_eq ?_
  · simp only [E, mul_add, Finset.mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
    · rw [norm_mul, Real.norm_eq_abs (P x), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hP x) (norm_nonneg _)
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Real.norm_eq_abs (G i x), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hG i x) (norm_nonneg _)
  · rw [show E = (fun x => M * (‖U x‖ + ∑ i, ‖V i x‖)) from rfl, integral_const_mul,
      integral_add hU.norm (integrable_finsetSum _ fun i _ => (hV i).norm),
      integral_finsetSum _ (fun i _ => (hV i).norm)]
    rfl

end QG.Scalar.Geometry
