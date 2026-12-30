import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearIntegratedJets
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTaperDerivatives

/-! Distance-moment bounds for the literal signed spectra, including the
inverse powers of the retained Cartesian radius. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical ComplexConjugate ContDiff FourierTransform Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition

namespace QG.Scalar.Evaporation.TerminalOutgoingDistanceJets

open TerminalActualShearIntegratedJets TerminalContractedPhase TerminalModePotentials
open TerminalOuterSymbolBudget TerminalPhysicalReflection

open private directQuadrature reflectedQuadrature signedRadialCoefficient_integrable from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
open private distanceSpectrum_eq_fourier from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalModePotentials
open private norm_iteratedFDeriv_norm_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTaperDerivatives
open private directionalJet_eq_fderiv from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget

set_option maxHeartbeats 1200000

/-- Absolute distance moment for the original coefficient and restricted
Lebesgue measure. -/
def distanceMoment (s : Set ℝ) (a : ℝ → ℂ) (i : ℕ) : ℝ :=
  ∫ d in s, ‖d‖ ^ i * ‖a d‖

private theorem distanceMoment_nonneg (s : Set ℝ) (a : ℝ → ℂ) (i : ℕ) :
    0 ≤ distanceMoment s a i :=
  integral_nonneg fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)

/-- On bounded distance data the absolute moments required by the signed
spectra are integrable and obey the ordinary support-radius bound. -/
theorem distanceMoments_of_compact {s : Set ℝ} (hs : MeasurableSet s) {D : ℝ}
    (hsD : s ⊆ closedBall (0 : ℝ) D) {a : ℝ → ℂ} (ha : IntegrableOn a s) (i : ℕ) :
    IntegrableOn (fun d => ‖d‖ ^ i * ‖a d‖) s ∧
      distanceMoment s a i ≤ D ^ i * ∫ d in s, ‖a d‖ := by
  have hB : ∀ᵐ d ∂volume.restrict s, ‖d‖ ^ i * ‖a d‖ ≤ D ^ i * ‖a d‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) hs] with d hd
    have hD : ‖d‖ ≤ D := by simpa only [mem_closedBall, dist_zero_right] using hsD hd
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hD _) (norm_nonneg _)
  have hi : IntegrableOn (fun d => ‖d‖ ^ i * ‖a d‖) s := by
    apply (ha.norm.const_mul (D ^ i)).mono'
      ((continuous_norm.pow i).aestronglyMeasurable.mul ha.norm.aestronglyMeasurable)
    exact hB.mono fun d hd => by
      change ‖‖d‖ ^ i * ‖a d‖‖ ≤ _
      simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ ‖d‖ ^ i * ‖a d‖)] using hd
  refine ⟨hi, ?_⟩
  unfold distanceMoment
  rw [← integral_const_mul]
  exact integral_mono_ae hi (ha.norm.const_mul (D ^ i)) hB

private theorem norm_signedRadialCoefficient (m : ModeIndex) (imaginary reflected : Bool)
    (z : ℂ) : ‖conj (signedRadialCoefficient m imaginary reflected z)‖ = ‖z‖ / 2 := by
  have hParity : |signedParity m| = 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using signedParity_norm m
  cases reflected <;> cases imaginary <;>
    simp [signedRadialCoefficient, directQuadrature, reflectedQuadrature, hParity] <;> ring

private theorem distanceSpectrum_smooth_and_iteratedDeriv_le {s : Set ℝ} (hs : MeasurableSet s)
    {a : ℝ → ℂ} (ha : IntegrableOn a s) (hm : ∀ i : ℕ, IntegrableOn (fun d => ‖d‖ ^ i * ‖a d‖) s)
    (m : ModeIndex) (imaginary reflected : Bool) :
    ContDiff ℝ ∞ (distanceSpectrum s m imaginary reflected a) ∧
      ∀ n r, ‖iteratedDeriv n (distanceSpectrum s m imaginary reflected a) r‖ ≤
        distanceMoment s a n / 2 := by
  let f : ℝ → ℂ := s.indicator fun d => conj (signedRadialCoefficient m imaginary reflected (a d))
  have hInt : Integrable f := (integrable_indicator_iff hs).mpr
    (signedRadialCoefficient_integrable m imaginary reflected ha)
  have hNorm (i : ℕ) : (fun d : ℝ => ‖d‖ ^ i * ‖f d‖) =
      s.indicator (fun d => ‖d‖ ^ i * ‖a d‖ / 2) := by
    funext d
    by_cases hd : d ∈ s
    · simp only [f, indicator_of_mem hd, norm_signedRadialCoefficient, ← mul_div_assoc]
    · simp [f, hd]
  have hMean (i : ℕ) : (∫ d, ‖d‖ ^ i * ‖f d‖) = distanceMoment s a i / 2 := by
    rw [hNorm, integral_indicator hs, distanceMoment, integral_div]
  have hMom (i : ℕ) : Integrable (fun d => ‖d‖ ^ i * ‖f d‖) := by
    rw [hNorm, integrable_indicator_iff hs]
    exact (hm i).div_const _
  have hMomSMul (i : ℕ) : Integrable (fun d : ℝ => d ^ i • f d) := by
    apply (integrable_norm_iff ((continuous_id.pow i).aestronglyMeasurable.smul
      hInt.aestronglyMeasurable)).mp
    change Integrable (fun d : ℝ => ‖d ^ i • f d‖)
    simpa only [norm_smul, norm_pow] using hMom i
  have hF : ContDiff ℝ ∞ (𝓕 f) := Real.contDiff_fourier (fun i _ => hMom i)
  let β : ℝ := (if reflected then 1 else -1) / (2 * Real.pi)
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hβ : ‖β‖ * (2 * Real.pi) = 1 := by
    have hsign : ‖(if reflected then (1 : ℝ) else -1)‖ = 1 := by cases reflected <;> simp
    change ‖(if reflected then (1 : ℝ) else -1) / (2 * Real.pi)‖ * (2 * Real.pi) = 1
    rw [norm_div, hsign, Real.norm_of_nonneg hπ.le, one_div, inv_mul_cancel₀ hπ.ne']
  have hSpec : distanceSpectrum s m imaginary reflected a = fun r => 𝓕 f (β * r) := by
    funext r
    rw [distanceSpectrum_eq_fourier hs]
    change 𝓕 f ((if reflected then r else -r) / (2 * Real.pi)) = _
    cases reflected <;> simp [β, div_eq_mul_inv, mul_comm]
  rw [hSpec]
  refine ⟨hF.comp (by fun_prop), fun n r => ?_⟩
  rw [iteratedDeriv_comp_const_smul (hF.of_le (by simp)) β, norm_smul, norm_pow]
  have hDerivative (w : ℝ) : ‖iteratedDeriv n (𝓕 f) w‖ ≤
      (2 * Real.pi) ^ n * (distanceMoment s a n / 2) := by
    rw [Real.iteratedDeriv_fourier (N := ⊤) (fun i _ => hMomSMul i) le_top, Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    have hcoeff (d : ℝ) : ‖(-2 * (Real.pi : ℂ) * Complex.I * (d : ℂ))‖ =
        (2 * Real.pi) * ‖d‖ := by
      simp [Real.norm_of_nonneg Real.pi_pos.le]
    simp only [Circle.norm_smul, norm_smul, norm_pow, hcoeff]
    calc
      _ = ∫ d : ℝ, (2 * Real.pi) ^ n * (‖d‖ ^ n * ‖f d‖) := by
        congr 1
        funext d
        rw [mul_pow, mul_assoc]
      _ = _ := by rw [integral_const_mul, hMean]
  calc
    _ ≤ ‖β‖ ^ n * ((2 * Real.pi) ^ n * (distanceMoment s a n / 2)) :=
      mul_le_mul_of_nonneg_left (hDerivative _) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by rw [← mul_assoc, ← mul_pow, hβ, one_pow, one_mul]

/-- Differentiation in the original spectral radius costs one distance
moment per derivative. Each literal sign carries half the moment, uniformly
in the reflection parity and in the real or imaginary quadrature. -/
theorem distanceSpectrum_iteratedDeriv_le {s : Set ℝ} (hs : MeasurableSet s)
    {a : ℝ → ℂ} (ha : IntegrableOn a s) (hm : ∀ i : ℕ, IntegrableOn (fun d => ‖d‖ ^ i * ‖a d‖) s)
    (m : ModeIndex) (imaginary reflected : Bool) (n : ℕ) (r : ℝ) :
    ‖iteratedDeriv n (distanceSpectrum s m imaginary reflected a) r‖ ≤
      distanceMoment s a n / 2 :=
  (distanceSpectrum_smooth_and_iteratedDeriv_le hs ha hm m imaginary reflected).2 n r

/-- The order-`i` distance moment contributes the inverse radius
to power `n - i` to an order-`n` Cartesian jet. -/
def distanceMomentPolynomial (s : Set ℝ) (a : ℝ → ℂ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), distanceMoment s a i * t⁻¹ ^ (n - i)

private theorem distanceMomentPolynomial_nonneg (s : Set ℝ) (a : ℝ → ℂ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 ≤ distanceMomentPolynomial s a t n :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (distanceMoment_nonneg s a i) (pow_nonneg (inv_nonneg.mpr ht.le) _)

private theorem radial_comp_fderiv_le (n : ℕ) :
    ∃ K > 0, ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g → ∀ (M : ℕ → ℝ),
      (∀ i r, ‖iteratedDeriv i g r‖ ≤ M i) → ∀ (x : Space3), x ≠ 0 →
      ‖iteratedFDeriv ℝ n (fun y : Space3 => g ‖y‖) x‖ ≤
        K * ∑ i ∈ Finset.range (n + 1), M i * ‖x‖⁻¹ ^ (n - i) := by
  choose B hB₀ hB using norm_iteratedFDeriv_norm_le
  let C := 1 + ∑ i ∈ Finset.range (n + 1), B i
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB₀ i)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hBC (i : ℕ) (hi : i ≤ n) : B i ≤ C :=
    (Finset.single_le_sum (fun j _ => hB₀ j) (Finset.mem_range_succ_iff.mpr hi)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨n.factorial * C ^ n, by positivity, ?_⟩
  intro g hg M hM x hx
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let f := fun y : Space3 => r⁻¹ * ‖y‖
  let G := fun z : ℝ => g (r * z)
  let U : Set Space3 := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hxU : x ∈ U := hx
  have hf (y : Space3) (hy : y ∈ U) : ContDiffAt ℝ ∞ f y :=
    contDiffAt_const.mul (contDiffAt_norm ℝ (show y ≠ 0 from hy))
  have hG : ContDiff ℝ ∞ G := hg.comp (by fun_prop)
  have hM₀ (i : ℕ) : 0 ≤ M i := (norm_nonneg _).trans (hM i 0)
  have hOuter (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i G (f x)‖ ≤ ∑ j ∈ Finset.range (n + 1), r ^ j * M j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    unfold G
    rw [iteratedDeriv_comp_const_smul (hg.of_le (by simp)) r, norm_smul, norm_pow,
      Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (hM i _) (pow_nonneg hr.le i)).trans
      (Finset.single_le_sum (fun j _ => mul_nonneg (pow_nonneg hr.le j) (hM₀ j))
        (Finset.mem_range_succ_iff.mpr hi))
  have hInner (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f U x‖ ≤ (C * r⁻¹) ^ i := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ((hf x hxU).of_le (by simp)) hxU]
    change ‖iteratedFDeriv ℝ i (fun y : Space3 => r⁻¹ • ‖y‖) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (contDiffAt_norm ℝ hx), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow]
    calc
      _ ≤ r⁻¹ * (B i * r * r⁻¹ ^ i) := mul_le_mul_of_nonneg_left (hB i x hx) (inv_nonneg.mpr hr.le)
      _ = B i * r⁻¹ ^ i := by rw [← mul_assoc, mul_left_comm r⁻¹, inv_mul_cancel₀ hr.ne', mul_one]
      _ ≤ C ^ i * r⁻¹ ^ i :=
        mul_le_mul_of_nonneg_right
          ((hBC i hi).trans (le_self_pow₀ hC (by omega : i ≠ 0))) (pow_nonneg (inv_nonneg.mpr hr.le) _)
  have hComp := norm_iteratedFDerivWithin_comp_le hG.contDiffOn
    (fun y hy => (hf y hy).contDiffWithinAt) (by simp : (n : ℕ∞ω) ≤ ∞)
    uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hxU
    (by simpa only [iteratedFDerivWithin_univ] using hOuter) hInner
  have he : G ∘ f = fun y : Space3 => g ‖y‖ := by
    funext y
    simp only [G, f, Function.comp_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    ((hG.contDiffAt.comp x (hf x hxU)).of_le (by simp)) hxU, he] at hComp
  refine hComp.trans_eq ?_
  rw [mul_pow]
  calc
    _ = (n.factorial : ℝ) * C ^ n *
        ∑ i ∈ Finset.range (n + 1), (r ^ i * M i) * r⁻¹ ^ n := by
          rw [← Finset.sum_mul]
          ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hin := Finset.mem_range_succ_iff.mp hi
      have hp : r ^ i * r⁻¹ ^ n = r⁻¹ ^ (n - i) := by
        calc
          _ = r ^ i * (r⁻¹ ^ i * r⁻¹ ^ (n - i)) := by rw [← pow_add, Nat.add_sub_of_le hin]
          _ = _ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
      rw [mul_right_comm, hp, mul_comm]

/-- The two signed distance spectra, composed with the retained radius,
obey an explicit moment polynomial at every order. The constant depends
only on order and the fixed Cartesian space. The same constant works for
every positive cutoff, distance set, amplitude, mode and quadrature. -/
theorem outgoingDistanceJetBudget_of_moments :
    ∃ K : ℕ → ℝ, (∀ n, 0 < K n) ∧
      ∀ {s : Set ℝ}, MeasurableSet s → ∀ {a : ℝ → ℂ}, IntegrableOn a s →
      (∀ i : ℕ, IntegrableOn (fun d => ‖d‖ ^ i * ‖a d‖) s) →
      ∀ (m : ModeIndex) (imaginary : Bool) {t : ℝ}, 0 < t →
      OutgoingDistanceJetBudget s m a imaginary t (fun n => K n * distanceMomentPolynomial s a t n) := by
  choose K hK hDeriv using radial_comp_fderiv_le
  refine ⟨K, hK, ?_⟩
  intro s hs a ha hm m imaginary t ht
  have hLeft := distanceSpectrum_smooth_and_iteratedDeriv_le hs ha hm m imaginary false
  have hRight := distanceSpectrum_smooth_and_iteratedDeriv_le hs ha hm m imaginary true
  let g := fun r => distanceSpectrum s m imaginary false a r + distanceSpectrum s m imaginary true a r
  have hg : ContDiff ℝ ∞ g := hLeft.1.add hRight.1
  have hM (i : ℕ) (r : ℝ) : ‖iteratedDeriv i g r‖ ≤ distanceMoment s a i := by
    unfold g
    rw [iteratedDeriv_fun_add (hLeft.1.contDiffAt.of_le (by simp))
      (hRight.1.contDiffAt.of_le (by simp))]
    exact (norm_add_le _ _).trans ((add_le_add (hLeft.2 i r) (hRight.2 i r)).trans_eq (by ring))
  refine ⟨fun n => mul_nonneg (hK n).le (distanceMomentPolynomial_nonneg s a ht n), ?_⟩
  intro n x u hx hu
  have hx₀ := norm_pos_iff.mp (ht.trans_le hx.1)
  have hgAt : ContDiffAt ℝ ∞ (fun y : Space3 => g ‖y‖) x :=
    hg.contDiffAt.comp x (contDiffAt_norm ℝ hx₀)
  change ‖directionalJet u n (fun y : Space3 => g ‖y‖) x‖ ≤ K n * distanceMomentPolynomial s a t n
  rw [directionalJet_eq_fderiv u x n hgAt]
  have hEval := (iteratedFDeriv ℝ n (fun y : Space3 => g ‖y‖) x).le_opNorm (fun _ => u)
  simp only [hu, Finset.prod_const_one, mul_one] at hEval
  apply hEval.trans ((hDeriv n g hg (distanceMoment s a) hM x hx₀).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (hK n).le
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ ht hx.1) _)
    (distanceMoment_nonneg s a i)

end QG.Scalar.Evaporation.TerminalOutgoingDistanceJets
