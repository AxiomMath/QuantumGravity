import QG.Boson.LabelBounds
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedWave

/-! The momentum multiplier commutator for the screened position window. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open Boson.TensorTests (screenCoordinate)
open private screenCoordinate_norm_le from QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen

set_option autoImplicit false
set_option maxHeartbeats 350000

private theorem moment_rows_integrable {F B : Space3 → ℝ}
    (hF : Measurable F) (hFi : Integrable F) (hF₀ : ∀ k, 0 ≤ F k)
    (hBi : Integrable B) (hB₀ : ∀ k, 0 ≤ B k) :
    ∀ᵐ p ∂volume, Integrable (fun k => F (k - p) * Real.sqrt (B k)) := by
  let W (x : Space3 × Space3) := F (x.2 - x.1) * B x.2
  have hWm : AEStronglyMeasurable W (volume.prod volume) :=
    (hF.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable.mul
      (hBi.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hWi : Integrable W (volume.prod volume) := by
    refine (integrable_prod_iff' hWm).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun k => (hFi.comp_sub_left k).mul_const (B k)
    · have hcol (k : Space3) : (∫ p, ‖W (p, k)‖) = (∫ z, F z) * B k := by
        simp only [W, Real.norm_of_nonneg (mul_nonneg (hF₀ _) (hB₀ _))]
        rw [integral_mul_const, integral_sub_left_eq_self F volume k]
      simpa only [hcol] using hBi.const_mul (∫ z, F z)
  filter_upwards [hWi.prod_right_ae] with p hp
  have hFp : Integrable (fun k => F (k - p)) := hFi.comp_sub_right p
  refine (hFp.add hp).mono' (hFp.1.mul hBi.1.aemeasurable.sqrt.aestronglyMeasurable)
    (ae_of_all _ fun k => ?_)
  have hroot : Real.sqrt (B k) ≤ 1 + B k := by
    nlinarith [Real.sq_sqrt (hB₀ k), Real.sqrt_nonneg (B k), sq_nonneg (Real.sqrt (B k) - 1)]
  change ‖F (k - p) * Real.sqrt (B k)‖ ≤ F (k - p) + F (k - p) * B k
  rw [Real.norm_of_nonneg (mul_nonneg (hF₀ _) (Real.sqrt_nonneg _))]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hroot (hF₀ (k - p))

/-- For Lebesgue-almost every output momentum and every component, the
commutator is bounded by the first-moment convolution against the incoming
fibre norm. The constant is the component count times the multiplier
Lipschitz bound on the two taper supports and is independent of the centre. -/
theorem trial_window_kernel_commutator_pointwise
    {g θ θ' m F : Space3 → ℝ} {R K : ℝ} (b : Space3) {f : Amp}
    (hg : Measurable g) (_hgi : Integrable g)
    (hθ : Measurable θ) (_hθ' : Measurable θ')
    (hθ₁ : ∀ k, |θ k| ≤ 1) (hθ'₁ : ∀ p, |θ' p| ≤ 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hm : Measurable m) (hm₂ : ∀ k, |m k| ≤ 2) (hK : 0 ≤ K)
    (hLip : ∀ p k, θ' p ≠ 0 → θ k ≠ 0 → |m p - m k| ≤ K * ‖k - p‖)
    (hF : Measurable F) (hFi : Integrable F) (hF₀ : ∀ z, 0 ≤ F z)
    (hKernel : ∀ p k, ‖trialWindowKernel g b p k‖ * ‖k - p‖ ≤ F (k - p))
    (hf : Amplitude f) :
    ∀ᵐ p ∂volume, ∀ i : Component,
      ‖(weightAmp m (trialLocalizedWave g θ θ' b f) -
          trialLocalizedWave g θ θ' b (weightAmp m f)) p i‖ ≤
        ((Fintype.card Component : ℝ) * K) * ∫ k, F (k - p) * Real.sqrt (ScalarModel.sq f k) := by
  let S := Metric.closedBall (0 : Space3) R
  have : IsFiniteMeasure ((volume : Measure Space3).restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : Space3) R).measure_lt_top
  have hTaper (d : Component) : Integrable (fun k => (θ k : ℂ) * f k d) := by
    have hloc : IntegrableOn (fun k => f k d) S :=
      ((hf.1 d).restrict S).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hcut : IntegrableOn (fun k => (θ k : ℂ) * f k d) S :=
      hloc.bdd_mul (Complex.continuous_ofReal.measurable.comp hθ).aestronglyMeasurable
        (ae_of_all _ fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hθ₁ k)
    refine (hcut.integrable_indicator measurableSet_closedBall).congr (ae_of_all _ fun k => ?_)
    by_cases hk : k ∈ S
    · exact Set.indicator_of_mem hk _
    · simp [Set.indicator_of_notMem hk, hθR k hk]
  let X (p k : Space3) (d : Component) :=
    trialWindowKernel g b p k * ((θ k : ℂ) * f k d)
  let D (p k : Space3) (i d : Component) :=
    ((θ' p : ℂ) * screenCoordinate d p i) * (((m p : ℂ) - m k) * X p k d)
  have hXi (p : Space3) (d : Component) : Integrable (fun k => X p k d) := by
    have hpair : Measurable (fun k : Space3 => (p, k)) :=
      measurable_const.prodMk measurable_id
    have hcomp := (trialWindowKernel_measurable hg b).comp hpair
    have h : Measurable (fun k => trialWindowKernel g b p k) := by
      simpa only [Function.comp_def] using hcomp
    exact (hTaper d).bdd_mul h.aestronglyMeasurable (ae_of_all _ (trialWindowKernel_norm_le g b p))
  have hMi (p : Space3) (d : Component) : Integrable (fun k => (m k : ℂ) * X p k d) :=
    (hXi p d).bdd_mul (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hm₂ k)
  have hcomm (p : Space3) (i : Component) :
      (weightAmp m (trialLocalizedWave g θ θ' b f) -
        trialLocalizedWave g θ θ' b (weightAmp m f)) p i = ∑ d, ∫ k, D p k i d := by
    simp only [weightAmp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, trialLocalizedWave,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    let c : ℂ := (θ' p : ℂ) * screenCoordinate d p i
    have hweighted :
        (∫ k, trialWindowKernel g b p k * ((θ k : ℂ) * ((m k : ℂ) * f k d))) =
          ∫ k, (m k : ℂ) * X p k d := by
      apply integral_congr_ae
      exact ae_of_all _ fun k => by dsimp [X]; ring
    change (m p : ℂ) * (c * ∫ k, X p k d) -
        c * (∫ k, trialWindowKernel g b p k * ((θ k : ℂ) * ((m k : ℂ) * f k d))) = _
    rw [hweighted, ← mul_assoc, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hXi p d).const_mul _) ((hMi p d).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun k => by dsimp [D, c]; ring)
  have hsq₀ (k : Space3) : 0 ≤ ScalarModel.sq f k :=
    Finset.sum_nonneg fun d _ => sq_nonneg ‖f k d‖
  have hsq : Integrable (ScalarModel.sq f) :=
    integrable_finsetSum _ fun d _ => (hf.1 d).norm.integrable_sq
  have hcoord (k : Space3) (d : Component) : ‖f k d‖ ≤ Real.sqrt (ScalarModel.sq f k) :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun a _ => sq_nonneg ‖f k a‖) (Finset.mem_univ d))
  have hterm (p k : Space3) (i d : Component) :
      ‖D p k i d‖ ≤ K * (F (k - p) * Real.sqrt (ScalarModel.sq f k)) := by
    have hnonneg := mul_nonneg hK (mul_nonneg (hF₀ (k - p)) (Real.sqrt_nonneg (ScalarModel.sq f k)))
    by_cases hp : θ' p = 0
    · simpa only [D, hp, Complex.ofReal_zero, zero_mul, norm_zero] using hnonneg
    by_cases hk : θ k = 0
    · simpa only [D, X, hk, Complex.ofReal_zero, zero_mul, mul_zero, norm_zero] using hnonneg
    calc
      _ = (|θ' p| * ‖screenCoordinate d p i‖ * |m p - m k| * |θ k|) *
          (‖trialWindowKernel g b p k‖ * ‖f k d‖) := by
        simp only [D, X, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        ring
      _ ≤ (1 * 1 * (K * ‖k - p‖) * 1) * (‖trialWindowKernel g b p k‖ * ‖f k d‖) := by
        gcongr
        · exact hθ'₁ p
        · exact screenCoordinate_norm_le p d i
        · exact hLip p k hp hk
        · exact hθ₁ k
      _ = K * (‖trialWindowKernel g b p k‖ * ‖k - p‖) * ‖f k d‖ := by ring
      _ ≤ K * F (k - p) * Real.sqrt (ScalarModel.sq f k) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hKernel p k) hK) (hcoord k d)
          (norm_nonneg _) (mul_nonneg hK (hF₀ _))
      _ = _ := mul_assoc _ _ _
  filter_upwards [moment_rows_integrable hF hFi hF₀ hsq hsq₀] with p hrow i
  rw [hcomm]
  calc
    _ ≤ ∑ d, ‖∫ k, D p k i d‖ := norm_sum_le _ _
    _ ≤ ∑ _d : Component, K * ∫ k, F (k - p) * Real.sqrt (ScalarModel.sq f k) := by
      refine Finset.sum_le_sum fun d _ => ?_
      simpa only [integral_const_mul] using
        norm_integral_le_of_norm_le (hrow.const_mul K) (ae_of_all _ fun k => hterm p k i d)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]

end QG.Scalar.Fields
