import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanReadout
import QG.Scalar.Fields.Operators.FreeFlightDerivative

/-! The physical Fourier flight reconstructed by signed spherical means. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel Boson QG.Canonical
open QG.Scalar.Geometry QG.Scalar.Geometry.AuxiliaryPrice
open private waveSine waveSine_hasDerivAt mul_waveSine from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderFreeWave
open private integrable_carrierPlane_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanReadout

private def sineDensity (t : ℝ) (q : Space3 → ℂ) (k : Space3) : ℂ :=
  (waveSine ‖k‖ t : ℂ) * q k

private def cosineDensity (t : ℝ) (q : Space3 → ℂ) (k : Space3) : ℂ :=
  (Real.cos (‖k‖ * t) : ℂ) * q k

private theorem waveSine_abs (r t : ℝ) : |waveSine r t| ≤ |t| := by
  rw [waveSine, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

private theorem hasDerivAt_sineRead {q : Space3 → ℂ} (hq : Integrable q)
    (t : ℝ) (r : Space3) :
    HasDerivAt (fun s => inverseReal (sineDensity s q) r)
      (inverseReal (cosineDensity t q) r) t := by
  let g (k : Space3) := cis ⟪k,r⟫_ℝ * q k
  have hg : Integrable g := integrable_carrierPlane_mul r hq
  let F (s : ℝ) (k : Space3) := (waveSine ‖k‖ s : ℂ) * g k
  let D (s : ℝ) (k : Space3) := (Real.cos (‖k‖ * s) : ℂ) * g k
  have hFmeas (s : ℝ) : AEStronglyMeasurable (F s) volume := by
    have hg' : Measurable (fun k : Space3 => (waveSine ‖k‖ s : ℂ)) := by
      unfold waveSine
      fun_prop
    exact hg'.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hin : Integrable (F t) := by
    apply (hg.norm.const_mul |t|).mono (hFmeas t)
    exact .of_forall fun k => by
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_abs, abs_of_nonneg (norm_nonneg (g k))]
      exact mul_le_mul_of_nonneg_right (waveSine_abs _ _) (norm_nonneg _)
  have hDm : AEStronglyMeasurable (D t) volume := by
    have hcos : Continuous (fun k : Space3 => (Real.cos (‖k‖ * t) : ℂ)) := by fun_prop
    exact hcos.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := D) (bound := fun k => ‖g k‖) (x₀ := t) (s := univ)
    univ_mem (.of_forall hFmeas) hin hDm
    (.of_forall fun k s _ => by
      change ‖(Real.cos (‖k‖ * s) : ℂ) * g k‖ ≤ ‖g k‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))
    hg.norm (.of_forall fun k s _ => (waveSine_hasDerivAt ‖k‖ s).ofReal_comp.mul_const _)).2
  have hreal := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).const_mul auxFourierNormalization
  have hF (s : ℝ) : F s = fun k => cis ⟪k,r⟫_ℝ * sineDensity s q k := by
    funext k
    unfold F g sineDensity
    ring
  have hD : D t = fun k => cis ⟪k,r⟫_ℝ * cosineDensity t q k := by
    funext k
    unfold D g cosineDensity
    ring
  simp only [Function.comp_def, Complex.reCLM_apply, hF, hD] at hreal
  exact hreal

private theorem sineRead_eq_sphere {q : Space3 → ℂ} (hq : Integrable q)
    (t : ℝ) (r : Space3) :
    inverseReal (sineDensity t q) r =
      t * ∫ ω, inverseReal q (r + t • ω) ∂carrierKirchhoffSphere := by
  let f : ModeDensity := fun _ => q
  have h := carrierMeanReadout_cylinderSineMultiplier 0 t f r hq
  have he (k : Space3) : cylinderSineMultiplier 0 t (0,k) * f 0 k = sineDensity t q k := by
    simp [cylinderSineMultiplier, shiftedFrequency, sineDensity, f]
  have hread (x : Space3) : (carrierMeanReadout f x).re = inverseReal q x := by
    simp [carrierMeanReadout, inverseReal, f, Complex.mul_re, auxFourierNormalization]
  have hs (x : Space3) : (carrierMeanReadout
      (fun l k => cylinderSineMultiplier 0 t (l,k) * f l k) x).re =
      inverseReal (sineDensity t q) x := by
    simp [carrierMeanReadout, inverseReal, he, Complex.mul_re, auxFourierNormalization]
  have hc : Continuous (fun ω : Space3 => carrierMeanReadout f (r + t • ω)) :=
    (continuous_carrierMeanReadout hq).comp (by fun_prop)
  let _ : IsProbabilityMeasure carrierKirchhoffSphere := carrierKirchhoffSphere_probability
  have hi : Integrable (fun ω : Space3 => carrierMeanReadout f (r + t • ω)) carrierKirchhoffSphere := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := Metric.closedBall (0 : Space3) 1)
      (ae_norm_le_one_carrierKirchhoffSphere.mono fun ω hω => by simpa [dist_zero_right] using hω)]
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h' := congrArg Complex.re h
  rw [hs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h'
  have hre : (∫ ω, carrierMeanReadout f (r + t • ω) ∂carrierKirchhoffSphere).re =
      ∫ ω, (carrierMeanReadout f (r + t • ω)).re ∂carrierKirchhoffSphere :=
    (integral_re hi).symm
  rw [hre] at h'
  simpa only [hread] using h'

private def positionFourier (v : Amp) (i : Component) (k : Space3) :=
  (v k i + realMate v k i) / (Real.sqrt 2 * ‖k‖ : ℝ)

private def velocityFourier (v : Amp) (i : Component) (k : Space3) :=
  -Complex.I * (v k i - realMate v k i) / Real.sqrt 2

private theorem positionFourier_integrable {v : Amp} (hv : SmoothEnergy v) (i : Component) :
    Integrable (positionFourier v i) := by
  have h := (positionDerivative_spectrum (a := []) (m := 2) (by simp) hv i).1
  apply (spectrum_integrable (hv 2) h 1 i).congr
  exact .of_forall fun k => by
    simp [positionFourier, positionFourierWeight, spatialWeight, div_eq_mul_inv, mul_comm]

private theorem velocityFourier_integrable {v : Amp} (hv : SmoothEnergy v) (i : Component) :
    Integrable (velocityFourier v i) := by
  have h := (velocityDerivative_spectrum (a := []) (m := 2) (by simp) hv i).1
  apply (spectrum_integrable (hv 2) h (-1) i).congr
  exact .of_forall fun k => by
    simp [velocityFourier, velocityFourierWeight, spatialWeight, div_eq_mul_inv]
    ring

private theorem positionFourier_free (t : ℝ) (v : Amp) (i : Component) {k : Space3}
    (hk : k ≠ 0) :
    positionFourier (freeFlight t v) i k =
      cosineDensity t (positionFourier v i) k + sineDensity t (velocityFourier v i) k := by
  let θ := ‖k‖ * t
  have he : Complex.exp (-(Complex.I * (t * ‖k‖ : ℝ))) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    have harg : -(Complex.I * (t * ‖k‖ : ℝ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ofReal_neg, θ, Complex.ofReal_mul]
      ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm, sub_eq_add_neg]
  have hmate : realMate (freeFlight t v) k i =
      ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) * realMate v k i := by
    simp only [realMate, freeFlight, norm_neg, he, map_mul, map_sub, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, sub_neg_eq_add]
  have hs : (Real.sin θ : ℂ) = (‖k‖ : ℂ) * (waveSine ‖k‖ t : ℂ) := by
    exact_mod_cast (mul_waveSine ‖k‖ t).symm
  have hkn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have htwo : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [positionFourier, hmate, freeFlight, neg_mul, he, cosineDensity, sineDensity, velocityFourier]
  simp only [Complex.ofReal_mul]
  change _ = (Real.cos θ : ℂ) * _ + _
  rw [hs]
  field_simp
  ring

/-- The full physical position slot of the free flight is Kirchhoff's
formula for its original real Cauchy pair on the unit sphere. -/
theorem flat_freeFlight_position_kirchhoff {v : Amp} (hv : SmoothEnergy v)
    (i : Component) (t : ℝ) (r : Space3) :
    position (freeFlight t v) i r =
      deriv (fun s : ℝ => s * ∫ ω, position v i (r + s • ω) ∂carrierKirchhoffSphere) t +
        t * ∫ ω, velocity v i (r + t • ω) ∂carrierKirchhoffSphere := by
  let q := positionFourier v i
  let p := velocityFourier v i
  have hq := positionFourier_integrable hv i
  have hp := velocityFourier_integrable hv i
  have heq : inverseReal (positionFourier (freeFlight t v) i) r =
      inverseReal (cosineDensity t q + sineDensity t p) r := by
    unfold inverseReal
    congr 2
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    rw [Pi.add_apply, positionFourier_free t v i hk]
  change inverseReal (positionFourier (freeFlight t v) i) r = _
  rw [heq]
  have hC : Integrable (cosineDensity t q) := by
    apply hq.mono ?_ (.of_forall fun k => ?_)
    · have h : Continuous (fun k : Space3 => (Real.cos (‖k‖ * t) : ℂ)) := by fun_prop
      exact h.aestronglyMeasurable.mul hq.aestronglyMeasurable
    · rw [cosineDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hS : Integrable (sineDensity t p) := by
    apply (hp.norm.const_mul |t|).mono ?_ (.of_forall fun k => ?_)
    · have h : Measurable (fun k : Space3 => (waveSine ‖k‖ t : ℂ)) := by
        unfold waveSine
        fun_prop
      exact h.aestronglyMeasurable.mul hp.aestronglyMeasurable
    · change ‖(waveSine ‖k‖ t : ℂ) * p k‖ ≤ ‖|t| * ‖p k‖‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg t) (norm_nonneg (p k)))]
      exact mul_le_mul_of_nonneg_right (waveSine_abs _ _) (norm_nonneg (p k))
  have hadd : inverseReal (cosineDensity t q + sineDensity t p) r =
      inverseReal (cosineDensity t q) r + inverseReal (sineDensity t p) r := by
    simp only [inverseReal, Pi.add_apply, mul_add]
    rw [integral_add (integrable_carrierPlane_mul r hC) (integrable_carrierPlane_mul r hS),
      Complex.add_re, mul_add]
  have hcos := (hasDerivAt_sineRead hq t r).deriv
  simp_rw [sineRead_eq_sphere hq] at hcos
  rw [hadd, ← hcos, sineRead_eq_sphere hp]
  rfl

end QG.Scalar.Laboratory
