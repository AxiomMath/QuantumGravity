import QG.Spectral.Events

/-! Transfer from continuous spectral calculus to cuts on asymptotic families.
The representing maps and their continuous-calculus comparison are inputs. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped BoundedContinuousFunction InnerProductSpace Topology

namespace QG.Scalar.Scattering

open private finiteLaw massUniv projectionRealInner from QG.Spectral.Events

variable {H G : Hilbert} {ι : Type*} {l : Filter ι}

private theorem finiteLaw_event_tendsto {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (h : Tendsto μ l (𝓝 ν)) (hν : ν ≠ 0) {B : Set ℝ}
    (hB : (ν : Measure ℝ) (frontier B) = 0) :
    Tendsto (fun t => μ t B) l (𝓝 (ν B)) := by
  have hNorm : ν.normalize (frontier B) = 0 := by
    rw [ν.normalize_eq_of_nonzero hν, show ν (frontier B) = 0 from by
      simp only [FiniteMeasure.coeFn_def, hB, ENNReal.toNNReal_zero], mul_zero]
  have hProb := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    (FiniteMeasure.tendsto_normalize_of_tendsto h hν) hNorm
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using h.mass.mul hProb

variable (S : Spectrum H) (R : Spectrum G) (J : ι → G.E →ₗ[ℂ] H.E)
variable (hInner : ∀ v w, Tendsto (fun t => ⟪J t v, J t w⟫_ℂ) l (𝓝 ⟪v, w⟫_ℂ))

include hInner in
private theorem realizingNorm (v : G.E) : Tendsto (fun t => ‖J t v‖) l (𝓝 ‖v‖) := by
  have h := (Complex.continuous_re.tendsto _).comp (hInner v v)
  change Tendsto (fun t => (⟪J t v, J t v⟫_ℂ).re) l (𝓝 (⟪v, v⟫_ℂ).re) at h
  simp only [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt

variable (hCalc : ∀ (f : ℝ →ᵇ ℂ) v, Tendsto
    (fun t => ‖S.bounded f (J t v) - J t (R.bounded f v)‖) l (𝓝 0))

include hInner hCalc in
private theorem realizingLaw (v : G.E) :
    Tendsto (fun t => finiteLaw S (J t v)) l (𝓝 (finiteLaw R v)) := by
  apply (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  have hf : IsBoundedBorel (f : ℝ → ℂ) :=
    ⟨f.continuous.measurable, ‖f‖, fun x => BoundedContinuousFunction.norm_coe_le_norm f x⟩
  have hError : Tendsto (fun t => ⟪J t v, S.bounded f (J t v) - J t (R.bounded f v)⟫_ℂ) l
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
    simpa only [mul_zero] using (realizingNorm J hInner v).mul (hCalc f v)
  have h := (hInner v (R.bounded f v)).add hError
  simpa only [inner_sub_right, add_sub_cancel, add_zero, boundedDiag _ hf, finiteLaw,
    FiniteMeasure.toMeasure_mk] using h

include hInner hCalc in
private theorem realizingProjectionNormSq {B : Set ℝ} (hB : MeasurableSet B) (v : G.E)
    (hNull : R.law v (frontier B) = 0) :
    Tendsto (fun t => ‖S.P B (J t v)‖ ^ 2) l (𝓝 (‖R.P B v‖ ^ 2)) := by
  by_cases hv : v = 0
  · simpa only [hv, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      tendsto_const_nhds (x := (0 : ℝ))
  have hNonzero : finiteLaw R v ≠ 0 := by
    intro h
    have hZero : R.law v univ = 0 :=
      congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ) univ) h
    rw [massUniv, ENNReal.ofReal_eq_zero] at hZero
    exact hv (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))
  have h := finiteLaw_event_tendsto (realizingLaw S R J hInner hCalc v) hNonzero hNull (B := B)
  have hr := (NNReal.continuous_coe.tendsto _).comp h
  change Tendsto (fun t => (S.law (J t v)).real B) l (𝓝 ((R.law v).real B)) at hr
  simpa only [Spectral.mass _ _ _ hB] using hr

include hInner hCalc in
/-- Continuous-calculus covariance and the asymptotic inner product law
imply strong covariance of all events with a zero induced frontier projection.
The filter can be either signed time end. -/
theorem trialProjection_asymptoticCovariance {B : Set ℝ} (hB : MeasurableSet B)
    (hNull : R.P (frontier B) = 0) (v : G.E) :
    Tendsto (fun t => ‖S.P B (J t v) - J t (R.P B v)‖) l (𝓝 0) := by
  let w := R.P B v
  have hLaw (u : G.E) : R.law u (frontier B) = 0 :=
    (lawZero R isClosed_frontier.measurableSet u).mpr (by rw [hNull, zero_apply])
  have hNorm (u : G.E) := realizingProjectionNormSq S R J hInner hCalc hB u (hLaw u)
  have hCross : Tendsto (fun t => (⟪J t w, S.P B (J t v)⟫_ℂ).re) l (𝓝 (⟪w, w⟫_ℂ).re) := by
    change Tendsto (fun t => (⟪J t w, S.P B (J t v)⟫_ℂ).re) l (𝓝 (⟪w, R.P B v⟫_ℂ).re)
    simpa only [projectionRealInner _ hB, map_add, map_sub] using
      ((hNorm (w + v)).sub (hNorm (w - v))).div_const 4
  have hw := (realizingNorm J hInner w).pow 2
  have hSq : Tendsto (fun t => ‖S.P B (J t v) - J t w‖ ^ 2) l (𝓝 0) := by
    have h := ((hw.sub (hCross.const_mul 2)).add (hNorm v))
    rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ) w] at h
    have he : ‖w‖ ^ 2 - 2 * ‖w‖ ^ 2 + ‖R.P B v‖ ^ 2 = 0 := by
      change ‖w‖ ^ 2 - 2 * ‖w‖ ^ 2 + ‖w‖ ^ 2 = 0
      ring
    rw [he] at h
    have hex (t : ι) : ‖S.P B (J t v) - J t w‖ ^ 2 =
        ‖J t w‖ ^ 2 - 2 * (⟪J t w, S.P B (J t v)⟫_ℂ).re + ‖S.P B (J t v)‖ ^ 2 := by
      rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
    simpa only [hex, Function.comp_apply] using h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hSq.sqrt

include hInner hCalc in
/-- The strict coarse cut inherits covariance from the continuous calculus
once its boundary point projection vanishes in the induced action. -/
theorem trialIio_asymptoticCovariance (b : ℝ) (hAtom : R.P {b} = 0) (v : G.E) :
    Tendsto (fun t => ‖S.P (Iio b) (J t v) - J t (R.P (Iio b) v)‖) l (𝓝 0) :=
  trialProjection_asymptoticCovariance S R J hInner hCalc measurableSet_Iio (by
    rwa [frontier_Iio]) v

include hInner hCalc in
/-- The half-open cell cut inherits covariance after excluding both boundary
point projections in the induced action. -/
theorem trialIco_asymptoticCovariance {a b : ℝ} (hab : a < b)
    (ha : R.P {a} = 0) (hb : R.P {b} = 0) (v : G.E) :
    Tendsto (fun t => ‖S.P (Ico a b) (J t v) - J t (R.P (Ico a b) v)‖) l (𝓝 0) := by
  apply trialProjection_asymptoticCovariance S R J hInner hCalc measurableSet_Ico _ v
  rw [frontier_Ico hab]
  apply ContinuousLinearMap.ext
  intro u
  rw [zero_apply, ← lawZero R (by measurability)]
  have h₁ : R.law u {a} = 0 :=
    (lawZero R (measurableSet_singleton _) u).mpr (by rw [ha, zero_apply])
  have h₂ : R.law u {b} = 0 :=
    (lawZero R (measurableSet_singleton _) u).mpr (by rw [hb, zero_apply])
  rw [show ({a, b} : Set ℝ) = {a} ∪ {b} by ext; simp [or_comm]]
  exact measure_union_null h₁ h₂


end QG.Scalar.Scattering
