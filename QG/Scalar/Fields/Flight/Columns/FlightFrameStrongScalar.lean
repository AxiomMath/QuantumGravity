import QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrum
import QG.Scalar.Geometry.Dirichlet.ScalarApprox

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

open private radial_partialD_inverseReal from QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrum
open private realInverseAngular realInverseAngular_toLp_ae spatialWeight_norm_le
  spatialWeight_measurable from QG.Scalar.Geometry.Dirichlet.Plancherel

theorem flight_frame_strong_scalar {v : FourierLp} {R : ℝ} (hR : 0 < R)
    (hv : ∀ᵐ k ∂volume, R < ‖k‖ → v k = 0) :
    Integrable (⇑v) ∧ (∃ u : ScalarCompletion 2, ∀ x, scalarDerivativeBCF [] (by simp) u x = inverseReal v x) ∧
    ∀ i : Axis, Integrable (derivWeight i v) ∧
      partialD (inverseReal v) i = inverseReal (derivWeight i v) := by
  let B := Metric.closedBall (0 : Space3) R
  have hv₂ : MemLp (⇑v) 2 volume := Lp.memLp v
  have hcut : B.indicator (⇑v) =ᵐ[volume] ⇑v := by
    filter_upwards [hv] with k hk
    by_cases h : k ∈ B
    · exact indicator_of_mem h _
    · have hout : R < ‖k‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right, not_le] using h
      rw [indicator_of_notMem h, hk hout]
  have hv₁ : Integrable (⇑v) := by
    have hB₂ : MemLp (B.indicator (⇑v)) 2 volume :=
      hv₂.indicator Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
    have hB₁ : MemLp (B.indicator (⇑v)) 1 volume :=
      hB₂.mono_exponent_of_measure_support_ne_top (fun _ h => indicator_of_notMem h _)
        measure_closedBall_lt_top.ne (by norm_num)
    exact memLp_one_iff_integrable.mp (hB₁.ae_eq hcut)
  have hbound (m : ℕ) : ∀ᵐ k ∂volume, ‖k‖ ^ m * ‖v k‖ ≤ R ^ m * ‖v k‖ := by
    filter_upwards [hv] with k hk
    by_cases h : ‖k‖ ≤ R
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg k) h m) (norm_nonneg _)
    · simp [hk (lt_of_not_ge h)]
  have hmeas (a : List Axis) : Measurable (spatialWeight a v) :=
    spatialWeight_measurable a (Lp.stronglyMeasurable v).measurable
  have hmoment (m : ℕ) : Integrable (fun k => ‖k‖ ^ m * ‖v k‖) := by
    refine (hv₁.norm.const_mul (R ^ m)).mono'
      ((measurable_norm.pow_const m).mul (Lp.stronglyMeasurable v).measurable.norm).aestronglyMeasurable ?_
    exact (hbound m).mono fun k hk => by
      rwa [Real.norm_of_nonneg (by positivity)]
  have hweight₁ (a : List Axis) : Integrable (spatialWeight a v) :=
    (hmoment a.length).mono' (hmeas a).aestronglyMeasurable
      (.of_forall (spatialWeight_norm_le a v))
  have hweight₂ (a : List Axis) : MemLp (spatialWeight a v) 2 volume := by
    refine (hv₂.norm.const_smul (R ^ a.length)).mono (hmeas a).aestronglyMeasurable ?_
    exact (hbound a.length).mono fun k hk => (spatialWeight_norm_le a v k).trans (by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg hR.le _),
        Real.norm_of_nonneg (norm_nonneg _)] using hk)
  have hfirst (a : List Axis) : Integrable (fun k => ‖k‖ * ‖spatialWeight a v k‖) := by
    refine (hmoment (a.length + 1)).mono'
      (measurable_norm.mul (hmeas a).norm).aestronglyMeasurable (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (by positivity), pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (spatialWeight_norm_le a v k) (norm_nonneg k)
  have haxis (a : List Axis) (i : Axis) :=
    (radial_partialD_inverseReal (hweight₁ a) (hfirst a)).2 i
  have hderiv (a : List Axis) :
      spatialDerivative (inverseReal v) a = inverseReal (spatialWeight a v) := by
    induction a with
    | nil => rfl
    | cons i a ih =>
        change partialD (spatialDerivative (inverseReal v) a) i = _
        rw [ih]
        exact haxis a i
  have inv_memLp {w : Space3 → ℂ} (hw₁ : Integrable w) (hw₂ : MemLp w 2 volume) :
      MemLp (inverseReal w) 2 volume :=
    (Lp.memLp (realInverseAngular (hw₂.toLp w))).ae_eq (realInverseAngular_toLp_ae hw₁ hw₂)
  have hsmooth (m : ℕ) : ContDiff ℝ m (inverseReal v) := by
    have hFourier : ContDiff ℝ m (𝓕 (⇑v)) :=
      Real.contDiff_fourier (fun n _ => hmoment n)
    have hscale : ContDiff ℝ m (fun x : Space3 => -((2 * Real.pi)⁻¹ • x)) :=
      (contDiff_id.const_smul ((2 * Real.pi)⁻¹)).neg
    rw [show inverseReal v = fun x => (radialAngularInverse v x).re from
      funext fun x => (radialAngularInverse_re v x).symm]
    simp only [radialAngularInverse, Real.fourierInv_eq_fourier_neg]
    exact Complex.reCLM.contDiff.comp (contDiff_const.mul (hFourier.comp hscale))
  have h₆ : MemLp (inverseReal v) 6 volume := by
    let C := (2 * Real.pi) ^ (-3 / 2 : ℝ) * ∫ k, ‖v k‖
    have hpoint (x : Space3) : ‖inverseReal v x‖ ≤ C := by
      rw [Real.norm_eq_abs, inverseReal, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_))
        (by positivity)
      congr 1
      funext k
      rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
    have h₂ := inv_memLp hv₁ hv₂
    apply (integrable_norm_rpow_iff h₂.aestronglyMeasurable
      (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
    have hpow : Integrable (fun x => ‖inverseReal v x‖ ^ (6 : ℕ)) := by
      refine ((h₂.integrable_norm_pow (p := 2) (by decide)).const_mul (C ^ 4)).mono'
        (h₂.aestronglyMeasurable.norm.pow 6) (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity), show (6 : ℕ) = 4 + 2 by decide, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hpoint x) 4)
        (sq_nonneg _)
    simpa using hpow
  obtain ⟨u, hu, _⟩ := exists_scalar_of_smooth (inverseReal v) hsmooth h₆ (fun a _ _ => by
    rw [hderiv a]
    exact inv_memLp (hweight₁ a) (hweight₂ a))
  exact ⟨hv₁, ⟨u, hu⟩, fun i => ⟨hweight₁ [i], haxis [] i⟩⟩

end QG.Scalar.Fields
