import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosine
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Cartesian decay when a changed pair meets two distinct phase groups. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private fibrePhase_measurable fibrePhase_norm from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion
open private axialCoordinates axialCoordinates_apply norm_axialCoordinates_sq
  transversePlane transverse_finrank from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosine

private theorem cis_integral_tendsto (f : ℝ → ℂ) :
    Tendsto (fun t : ℝ => ∫ x, cis (-(t * x)) * f x) (cocompact ℝ) (𝓝 0) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hscale : Tendsto (fun t : ℝ => t / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
    rw [← comap_norm_atTop, tendsto_comap_iff]
    change Tendsto (fun t : ℝ => ‖t / (2 * Real.pi)‖) (cocompact ℝ) atTop
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos hπ]
    have hn : Tendsto (fun t : ℝ => ‖t‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    exact (show Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop by simpa using hn).atTop_div_const hπ
  refine ((Real.zero_at_infty_fourier f).comp hscale).congr fun t => ?_
  dsimp only [Function.comp_apply]
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have h : -2 * Real.pi * x * (t / (2 * Real.pi)) = -(t * x) := by
      field_simp [Real.pi_ne_zero]
    dsimp only
    rw [h, cis, mul_comm Complex.I, smul_eq_mul]

/-- Change from a longitudinal coordinate to a strictly monotone phase.
Only the actual Lebesgue integral and its change-of-variables factor enter. -/
private theorem tendsto_injectivePhase_oscillation {e d : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt e (d x) x) (hpos : ∀ x, 0 < d x) {f : ℝ → ℂ} :
    Tendsto (fun t : ℝ => ∫ x, cis (-(t * e x)) * f x) (cocompact ℝ) (𝓝 0) := by
  have hinj : Function.Injective e := (strictMono_of_deriv_pos (f := e) fun x => by
    rw [(hd x).deriv]
    exact hpos x).injective
  let g (y : ℝ) := (e '' univ).indicator
    (fun y => let x := Function.invFunOn e univ y; ((d x : ℂ)⁻¹) * f x) y
  have he : MeasurableEmbedding e :=
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).measurableEmbedding hinj
  have hm : MeasurableSet (e '' univ) := he.measurableSet_image.mpr MeasurableSet.univ
  have hg (x : ℝ) : g (e x) = ((d x : ℂ)⁻¹) * f x := by
    unfold g
    rw [indicator_of_mem (mem_image_of_mem e (mem_univ x)),
      hinj.injOn.leftInvOn_invFunOn (mem_univ x)]
  refine (cis_integral_tendsto g).congr fun t => ?_
  let G (y : ℝ) := cis (-(t * y)) * g y
  have hG : (e '' univ).indicator G = G := by
    funext y
    by_cases hy : y ∈ e '' univ
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      simp only [G, g, indicator_of_notMem hy, mul_zero]
  change (∫ y, G y) = _
  rw [← hG, integral_indicator hm,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (hd x).hasDerivWithinAt) hinj.injOn, Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change |d x| • G (e x) = cis (-(t * e x)) * f x
  simp only [abs_of_pos (hpos x), Complex.real_smul, G, hg]
  rw [show (d x : ℂ) * (cis (-(t * e x)) * ((d x : ℂ)⁻¹ * f x)) =
      ((d x : ℂ) * (d x : ℂ)⁻¹) * (cis (-(t * e x)) * f x) by ring,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos x).ne'), one_mul]

private def axialHypotenuse (r x : ℝ) := Real.sqrt (x^2 + r^2)

private theorem axialHypotenuse_pos {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 < axialHypotenuse r x := Real.sqrt_pos_of_pos (by positivity)

private theorem axialHypotenuse_hasDerivAt {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (axialHypotenuse r) (x / axialHypotenuse r x) x := by
  have htotal : 0 < x^2 + r^2 := by positivity
  have hs : HasDerivAt (fun z : ℝ => z^2 + r^2) (2*x) x := by
    simpa using (((hasDerivAt_id x).pow 2).add_const (r^2))
  have h := (Real.hasDerivAt_sqrt htotal.ne').comp x hs
  have hcoeff : 1 / (2 * Real.sqrt (x^2+r^2)) * (2*x) = x / axialHypotenuse r x := by
    unfold axialHypotenuse
    field_simp [(Real.sqrt_pos_of_pos htotal).ne']
  rw [hcoeff] at h
  change HasDerivAt (fun z : ℝ => Real.sqrt (z^2+r^2)) (x / axialHypotenuse r x) x
  exact h

private theorem axialHypotenuse_slope_strictMono {r : ℝ} (hr : 0 < r) :
    StrictMono (fun x => x / axialHypotenuse r x) := by
  apply strictMono_of_deriv_pos
  intro x
  have hs := axialHypotenuse_pos hr x
  have hs' : (axialHypotenuse r x)^2 = x^2 + r^2 := Real.sq_sqrt (by positivity)
  change 0 < deriv ((id : ℝ → ℝ) / axialHypotenuse r) x
  rw [((hasDerivAt_id x).div (axialHypotenuse_hasDerivAt hr x) hs.ne').deriv]
  simp only [id_eq]
  apply div_pos _ (sq_pos_of_pos hs)
  have he : 1 * axialHypotenuse r x - x * (x / axialHypotenuse r x) =
      r^2 / axialHypotenuse r x := by
    apply (eq_div_iff hs.ne').mpr
    field_simp [hs.ne']
    nlinarith only [hs']
  rw [he]
  exact div_pos (sq_pos_of_pos hr) hs

/-- Positive transverse radius makes the longitudinal norm difference
strictly increasing when the spatial total is positive. -/
theorem tendsto_axialNormDifference_oscillation {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (f : ℝ → ℂ) :
    Tendsto (fun t : ℝ => ∫ x,
      cis (-(t * (axialHypotenuse r x - axialHypotenuse r (x-d)))) * f x)
      (cocompact ℝ) (𝓝 0) := by
  refine tendsto_injectivePhase_oscillation (d := fun x =>
    x / axialHypotenuse r x - (x-d) / axialHypotenuse r (x-d)) ?_ ?_
  · intro x
    have hshift : HasDerivAt (fun y => axialHypotenuse r (y-d))
        ((x-d) / axialHypotenuse r (x-d)) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        ((axialHypotenuse_hasDerivAt hr (x-d)).comp x ((hasDerivAt_id x).sub_const d))
    exact (axialHypotenuse_hasDerivAt hr x).sub hshift
  · intro x
    exact sub_pos.mpr (axialHypotenuse_slope_strictMono hr (sub_lt_self x hd))

/-- The opposite-sign pair disperses on the original Cartesian fibre, at
every nonzero total. The longitudinal coordinate is parallel to that total. -/
theorem tendsto_cartesianPair_difference_oscillation {P : Space3} (hP : P ≠ 0)
    {f : Space3 → ℂ} (hm : Measurable f) (hi : Integrable f) :
    Tendsto (fun t : ℝ => ∫ q, cis (-(t * (‖q‖ - ‖P-q‖))) * f q)
      (cocompact ℝ) (𝓝 0) := by
  let d := ‖P‖
  have hd : 0 < d := norm_pos_iff.mpr hP
  let u : Angle := ⟨d⁻¹ • P, by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg hd.le, show ‖P‖ = d from rfl, inv_mul_cancel₀ hd.ne']⟩
  let e : (ℝ × transversePlane u) ≃ᵐ Space3 :=
    (MeasurableEquiv.toLp 2 _).trans (axialCoordinates u).toMeasurableEquiv
  let μ := (volume : Measure (transversePlane u))
  let ν := (volume : Measure ℝ).prod μ
  have he : MeasurePreserving e ν volume := by
    change MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (transversePlane u))) volume
    rw [← Measure.volume_eq_prod]
    exact (WithLp.volume_preserving_toLp _ _).trans (axialCoordinates u).measurePreserving
  have hPu : P = d • u.val := by
    change P = d • d⁻¹ • P
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hnorm (x : ℝ) (y : transversePlane u) : ‖e (x,y)‖ = axialHypotenuse ‖y‖ x := by
    change ‖axialCoordinates u (WithLp.toLp 2 (x,y))‖ = _
    unfold axialHypotenuse
    rw [← norm_axialCoordinates_sq u x y, Real.sqrt_sq (norm_nonneg _)]
  have hcoord (x : ℝ) (y : transversePlane u) : P - e (x,y) = e (d-x,-y) := by
    change P - axialCoordinates u (WithLp.toLp 2 (x,y)) =
      axialCoordinates u (WithLp.toLp 2 (d-x,-y))
    rw [axialCoordinates_apply, axialCoordinates_apply, hPu, Submodule.coe_neg]
    module
  have hphase (x : ℝ) (y : transversePlane u) : ‖e (x,y)‖ - ‖P - e (x,y)‖ =
      axialHypotenuse ‖y‖ x - axialHypotenuse ‖y‖ (x-d) := by
    rw [hnorm, hcoord, hnorm, norm_neg, show d-x = -(x-d) by ring]
    simp only [axialHypotenuse, neg_sq]
  let F (t : ℝ) (q : Space3) := cis (-(t * (‖q‖ - ‖P-q‖))) * f q
  have hmF (t : ℝ) : Measurable (F t) := by
    exact (fibrePhase_measurable (by fun_prop)).mul hm
  have hiF (t : ℝ) : Integrable (F t) := by
    refine hi.norm.mono (hmF t).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    simp only [F, norm_mul, fibrePhase_norm, one_mul, norm_norm, le_refl]
  have hcomp (t : ℝ) : Integrable (F t ∘ e) ν := he.integrable_comp_of_integrable (hiF t)
  have hbase : Integrable (f ∘ e) ν := he.integrable_comp_of_integrable hi
  let B (t : ℝ) (y : transversePlane u) := ∫ x : ℝ, F t (e (x,y))
  have hBm (t : ℝ) : AEStronglyMeasurable (B t) μ := by
    let g (z : transversePlane u × ℝ) := F t (e (z.2,z.1))
    have hg : Measurable g := (hmF t).comp (he.measurable.comp measurable_swap)
    exact hg.aestronglyMeasurable.integral_prod_right'
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  let : Nontrivial (transversePlane u) := Module.nontrivial_of_finrank_eq_succ (transverse_finrank u)
  have htransverse : ∀ᵐ y ∂μ, y ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change μ ({0} : Set (transversePlane u)) = 0
    exact measure_singleton _
  have hl : Tendsto (fun t => ∫ y, B t y ∂μ) (cocompact ℝ) (𝓝 (∫ _ : transversePlane u, 0 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ∫ x : ℝ, ‖f (e (x,y))‖) (Eventually.of_forall hBm)
      (Eventually.of_forall fun t => Eventually.of_forall fun y => ?_)
      hbase.integral_norm_prod_right ?_
    · simpa only [B, F, norm_mul, fibrePhase_norm, one_mul] using
        norm_integral_le_integral_norm (fun x : ℝ => F t (e (x,y)))
    · filter_upwards [htransverse] with y hy
      exact (tendsto_axialNormDifference_oscillation (norm_pos_iff.mpr hy) hd
        (fun x => f (e (x,y)))).congr fun t => integral_congr_ae
          (Eventually.of_forall fun x => by simp only [F, hphase])
  rw [integral_zero] at hl
  refine hl.congr fun t => ?_
  change (∫ y, B t y ∂μ) = ∫ q, F t q
  rw [← he.integral_comp e.measurableEmbedding]
  exact (integral_prod_symm _ (hcomp t)).symm

/-- The exact two moving group contributions after fixing all other
coordinates. The offsets include the frozen legs in the two groups. -/
def splitPairEnergy (firstNegative secondNegative : Bool) (a b q : Space3) : ℝ :=
  (if firstNegative then (-1 : ℝ) else 1) * ‖q+a‖ +
    (if secondNegative then (-1 : ℝ) else 1) * ‖b-q‖

private theorem tendsto_negated_pair_phase (e : Space3 → ℝ) (f : Space3 → ℂ)
    (h : Tendsto (fun t : ℝ => ∫ q, cis (-(t * e q)) * f q) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t : ℝ => ∫ q, cis (-(t * -e q)) * f q) (cocompact ℝ) (𝓝 0) := by
  refine (h.comp (Homeomorph.neg ℝ).toCocompactMap.cocompact_tendsto').congr fun t => ?_
  change (∫ q, cis (-(-t * e q)) * f q) = ∫ q, cis (-(t * -e q)) * f q
  simp only [neg_mul, mul_neg]

private theorem tendsto_cartesianPair_signed (ϑ : Cutoff)
    (firstNegative secondNegative : Bool) (P : Space3)
    (hP : firstNegative ≠ secondNegative → P ≠ 0)
    {f : Space3 → ℂ} (hm : Measurable f) (hi : Integrable f) :
    Tendsto (fun t : ℝ => ∫ q, cis (-(t * splitPairEnergy firstNegative secondNegative 0 P q)) * f q)
      (cocompact ℝ) (𝓝 0) := by
  cases firstNegative <;> cases secondNegative
  · simpa only [splitPairEnergy, Bool.false_eq_true, ite_false, one_mul, add_zero] using
      tendsto_cartesianPair_oscillation ϑ P hm hi
  · simpa only [splitPairEnergy, Bool.false_eq_true, ite_false, ite_true, one_mul, add_zero,
      neg_one_mul, sub_eq_add_neg] using
      tendsto_cartesianPair_difference_oscillation (hP (by decide)) hm hi
  · simpa only [splitPairEnergy, Bool.false_eq_true, ite_false, ite_true, one_mul, add_zero,
      neg_one_mul, sub_eq_add_neg, neg_add, neg_neg] using
      tendsto_negated_pair_phase (fun q => ‖q‖ - ‖P-q‖) f
        (tendsto_cartesianPair_difference_oscillation (hP (by decide)) hm hi)
  · simpa only [splitPairEnergy, ite_true, add_zero, neg_one_mul, neg_add] using
      tendsto_negated_pair_phase (fun q => ‖q‖ + ‖P-q‖) f
        (tendsto_cartesianPair_oscillation ϑ P hm hi)

/-- Exact signed split-pair decay on the shifted Cartesian coordinates.
The mixed-sign case requires that the two group totals do not sum to zero. -/
theorem tendsto_splitPair_oscillation (ϑ : Cutoff) (firstNegative secondNegative : Bool)
    (a b : Space3) (hP : firstNegative ≠ secondNegative → b+a ≠ 0)
    {f : Space3 → ℂ} (hm : Measurable f) (hi : Integrable f) :
    Tendsto (fun t : ℝ => ∫ q, cis (-(t * splitPairEnergy firstNegative secondNegative a b q)) * f q)
      (cocompact ℝ) (𝓝 0) := by
  let g (q : Space3) := f (q-a)
  have hgm : Measurable g := hm.comp (measurable_id.sub_const a)
  have hgi : Integrable g := by
    simp only [g, sub_eq_add_neg]
    exact (measurePreserving_add_right (volume : Measure Space3) (-a)).integrable_comp_of_integrable (g := f) hi
  refine (tendsto_cartesianPair_signed ϑ firstNegative secondNegative (b+a) hP hgm hgi).congr
    fun t => ?_
  let G (q : Space3) := cis (-(t * splitPairEnergy firstNegative secondNegative 0 (b+a) q)) * g q
  change (∫ q, G q) = _
  rw [← integral_add_right_eq_self G a]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [G, g, add_sub_cancel_right, splitPairEnergy, add_zero]
  rw [show b + a - (q+a) = b-q by abel]

end QG.Scalar.Scattering
