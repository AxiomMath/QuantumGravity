import QG.Scalar.Fields.Transfers.MovingHardSpectatorAverage
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The Fourier truncation at the hard spectator separation length. -/

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

private def hardSpectatorPositionBump : ContDiffBump (0 : Space3) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Concrete smooth radial position bump with the booked radii. -/
def hardSpectatorEta : 𝓢(Space3, ℂ) :=
  (hardSpectatorPositionBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hardSpectatorPositionBump.contDiff)

theorem hardSpectatorEta_one (x : Space3) (hx : ‖x‖ ≤ 1) : hardSpectatorEta x = 1 := by
  change (hardSpectatorPositionBump x : ℂ) = 1
  rw [hardSpectatorPositionBump.one_of_mem_closedBall (by simpa [hardSpectatorPositionBump] using hx),
    Complex.ofReal_one]

theorem hardSpectatorEta_zero (x : Space3) (hx : 2 ≤ ‖x‖) : hardSpectatorEta x = 0 := by
  change (hardSpectatorPositionBump x : ℂ) = 0
  rw [hardSpectatorPositionBump.zero_of_le_dist (by simpa [hardSpectatorPositionBump] using hx),
    Complex.ofReal_zero]

private def hardSpectatorCycles : Space3 ≃L[ℝ] Space3 :=
  (LinearEquiv.smulOfNeZero ℝ Space3 (2*Real.pi) (by positivity)).toContinuousLinearEquiv

/-- Fourier density in angular wave numbers. The spatial argument of the
underlying Mathlib Fourier transform is measured in cycles. -/
def hardSpectatorAngularEta : 𝓢(Space3, ℂ) :=
  𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ hardSpectatorCycles hardSpectatorEta)

private def hardSpectatorFourierBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Fourier density of the truncated position bump, in the normalized
frequency integrated against the original spatial Lebesgue measure. -/
def hardSpectatorDensity (r : ℝ) (q : Space3) : ℂ :=
  (hardSpectatorFourierBump (‖q‖ / r ^ (1/6 : ℝ)) : ℂ) * hardSpectatorAngularEta q

theorem hardSpectatorDensity_integrable (r : ℝ) : Integrable (hardSpectatorDensity r) := by
  refine (hardSpectatorAngularEta.integrable.norm).mono' (by
    apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp
      (hardSpectatorFourierBump.continuous.comp (continuous_norm.div_const _))).mul
        hardSpectatorAngularEta.continuous) ?_
  refine Eventually.of_forall fun q => ?_
  simp only [hardSpectatorDensity, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    hardSpectatorFourierBump.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) hardSpectatorFourierBump.le_one

theorem hardSpectatorDensity_normIntegral (r : ℝ) :
    (∫ q, ‖hardSpectatorDensity r q‖) ≤ ∫ q, ‖hardSpectatorAngularEta q‖ := by
  refine integral_mono (hardSpectatorDensity_integrable r).norm hardSpectatorAngularEta.integrable.norm
    fun q => ?_
  simp only [hardSpectatorDensity, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    hardSpectatorFourierBump.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) hardSpectatorFourierBump.le_one

theorem hardSpectatorDensity_support {r : ℝ} (hr : 0 < r) {q : Space3}
    (hq : hardSpectatorDensity r q ≠ 0) :
    ‖q‖ < 2 * r ^ (1/6 : ℝ) := by
  have hpos : 0 < r ^ (1/6 : ℝ) := Real.rpow_pos_of_pos hr _
  by_contra! ht
  apply hq
  have hB : hardSpectatorFourierBump (‖q‖ / r ^ (1/6 : ℝ)) = 0 := by
    apply hardSpectatorFourierBump.zero_of_le_dist
    have h := (le_div_iff₀ hpos).mpr ht
    change 2 ≤ dist (‖q‖ / r ^ (1/6 : ℝ)) 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg q) hpos.le)]
    exact h
  rw [hardSpectatorDensity, hB, Complex.ofReal_zero, zero_mul]

theorem hardSpectatorDensity_agrees {r : ℝ} (hr : 0 < r) {q : Space3}
    (hq : ‖q‖ ≤ r ^ (1/6 : ℝ)) : hardSpectatorDensity r q = hardSpectatorAngularEta q := by
  have hpos := Real.rpow_pos_of_pos hr (1/6 : ℝ)
  have hB : hardSpectatorFourierBump (‖q‖ / r ^ (1/6 : ℝ)) = 1 := by
    apply hardSpectatorFourierBump.one_of_mem_closedBall
    change dist (‖q‖ / r ^ (1/6 : ℝ)) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg q) hpos.le)]
    exact (div_le_one₀ hpos).mpr hq
  rw [hardSpectatorDensity, hB, Complex.ofReal_one, one_mul]

theorem hardSpectatorDensity_error (r : ℝ) (q : Space3) :
    ‖hardSpectatorDensity r q - hardSpectatorAngularEta q‖ ≤ ‖hardSpectatorAngularEta q‖ := by
  let c := hardSpectatorFourierBump (‖q‖ / r ^ (1/6 : ℝ))
  have hc₀ : 0 ≤ c := hardSpectatorFourierBump.nonneg
  have hc₁ : c ≤ 1 := hardSpectatorFourierBump.le_one
  have h : hardSpectatorDensity r q - hardSpectatorAngularEta q =
      ((c-1 : ℝ) : ℂ) * hardSpectatorAngularEta q := by
    change (c : ℂ) * hardSpectatorAngularEta q - hardSpectatorAngularEta q = _
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hc₁)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- The inverse Fourier reconstruction in physical position, with the
angular frequency paired directly against the position vector. -/
def hardSpectatorEtaTruncated (r : ℝ) (x : Space3) : ℂ :=
  (𝓕⁻ (hardSpectatorDensity r)) ((2*Real.pi)⁻¹ • x)

theorem hardSpectatorAngularEta_inversion (x : Space3) :
    (𝓕⁻ (hardSpectatorAngularEta : Space3 → ℂ)) ((2*Real.pi)⁻¹ • x) = hardSpectatorEta x := by
  rw [← SchwartzMap.fourierInv_coe, hardSpectatorAngularEta, FourierTransform.fourierInv_fourier_eq]
  change hardSpectatorEta ((2*Real.pi) • ((2*Real.pi)⁻¹ • x)) = hardSpectatorEta x
  have hp : (2*Real.pi : ℝ) ≠ 0 := by positivity
  rw [smul_inv_smul₀ hp]

/-- Spectator momentum transferred by the normalized Fourier variable.
The sign uses inverse Fourier in the position representation. -/
def hardSpectatorOneTransfer {l : ℕ} (r : ℝ) (j : Fin l) (k : Space3) : Shell l :=
  fun i => if i = j then -(r ^ (-2/3 : ℝ)) • k else 0

theorem hardSpectatorOneTransfer_measurable {l : ℕ} (r : ℝ) (j : Fin l) :
    Measurable (hardSpectatorOneTransfer r j) := by
  apply Measurable.of_eval
  intro i
  by_cases hij : i = j
  · simp only [hardSpectatorOneTransfer, ite_eq_left hij]
    have hc : Continuous (fun _ : Space3 => -(r ^ (-2/3 : ℝ))) := continuous_const
    exact (hc.smul continuous_id).measurable
  · simp [hardSpectatorOneTransfer, hij, measurable_const]

/-- The Fourier cutoff at radius r^(1/6) and separation length r^(2/3)
produce the exact r^(-1/2) transfer scale in wave number. -/
theorem hardSpectatorOneTransfer_support {l : ℕ} {r : ℝ} (hr : 0 < r) (j : Fin l)
    {q : Space3} (hq : hardSpectatorDensity r q ≠ 0) :
    (∑ i, ‖hardSpectatorOneTransfer r j q i‖) ≤ 2 * r ^ (-1/2 : ℝ) := by
  classical
  simp only [hardSpectatorOneTransfer, apply_ite (‖·‖), norm_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, norm_smul, norm_neg,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc
    _ ≤ r ^ (-2/3 : ℝ) * (2 * r ^ (1/6 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hardSpectatorDensity_support hr hq).le (Real.rpow_nonneg hr.le _)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hr]
      congr 1
      norm_num

/-- One separated position factor on the labelled hard carrier, with
the identity term kept as the atom of its Fourier measure. -/
def hardSpectatorSeparatedFactor (a : ℕ) {l : ℕ} (r : ℝ) (j : Fin l) :
    HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 a l :=
  1 - hardSpectatorAverage (hardSpectatorOneTransfer_measurable r j) (hardSpectatorDensity_integrable r)

theorem hardSpectatorSeparatedFactor_norm (a : ℕ) {l : ℕ} (r : ℝ) (j : Fin l) :
    ‖hardSpectatorSeparatedFactor a r j‖ ≤ 1 + ∫ q, ‖hardSpectatorAngularEta q‖ := by
  unfold hardSpectatorSeparatedFactor
  calc
    _ ≤ ‖(1 : HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 a l)‖ +
        ‖hardSpectatorAverage (a := a) (hardSpectatorOneTransfer_measurable r j)
          (hardSpectatorDensity_integrable r)‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (ContinuousLinearMap.norm_id_le)
      ((hardSpectatorAverage_norm _ _).trans (hardSpectatorDensity_normIntegral r))

end QG.Scalar.Fields
