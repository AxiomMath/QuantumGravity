import QG.Scalar.Geometry.Dirichlet.StationaryEnergy
import QG.Scalar.Geometry.Dirichlet.MetricSlope
import QG.Scalar.Geometry.ForwardRates.SpectralLoadPairing
import QG.Scalar.Geometry.Dirichlet.ScalarTransfer
import QG.Scalar.Geometry.Dirichlet.MonomialSlope

/-! The full action and its analytic free load on the strong field space. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem freeMetric_coordinates (c : Constants) (l : Axis × Axis) {v : Amp}
    (hv : X 2 v) :
    freeMetric c l (coordinates 2 v) = c.kappa • positionInput (tt l.1 l.2) (coordinates 2 v) := by
  change kr l.1 l.2 • slot (false, none) 0 +
    c.kappa • positionInput (tt l.1 l.2) (freeProjection (coordinates 2 v)) = _
  simp only [map_zero, smul_zero, zero_add, freeProjection_eq hv]

private theorem freeMetric_gradient_pair (c : Constants) (l : Axis × Axis) (k : Axis)
    {v : Amp} (hv : X 2 v) (u : Rate) :
    ⟪u, gradientRate k (freeMetric c l (coordinates 2 (smoothAmp v)))⟫_ℝ =
      ⟪rateValue u, rateValue (gradientRate k (freeMetric c l (coordinates 2 v)))⟫_ℝ := by
  simp only [freeMetric_coordinates c l (smoothAmp_X hv), freeMetric_coordinates c l hv, map_smul]
  rw [real_inner_smul_right u, real_inner_smul_right (rateValue u),
    positionGradientInput_smoothAmp_pair hv u (tt l.1 l.2) k]

private theorem freeMetric_pair (c : Constants) (l : Axis × Axis) (v : Amp)
    (hv : X 2 v) (u w : Rate) :
    valuePair u w (freeMetric c l (coordinates 2 (smoothAmp v))) =
      ⟪rateValue (rateMul (freeMetric c l (coordinates 2 v)) u), rateValue w⟫_ℝ :=
  valuePair_transfer (freeMetric_gradient_pair c l · hv) u w

private theorem momentumRate_coordinates (c : Constants) (i j : Axis) {v : Amp}
    (hv : X 2 v) :
    fieldRate c (.inr (.inl (i, j))) (coordinates 2 v, 0) =
      c.kappa⁻¹ • velocityInput (tt i j) (coordinates 2 v) := by
  let A (k l : Axis) : FieldInput →L[ℝ] Rate :=
    gradientRate k ∘L slot (false, some l) ∘L ContinuousLinearMap.snd ℝ Phase (Auxiliary 2)
  have hA (k l : Axis) : A k l (coordinates 2 v, 0) = 0 := by
    change gradientRate k (slot (false, some l) 0) = 0
    rw [map_zero, map_zero]
  change c.kappa⁻¹ • velocityInput (tt i j) (freeProjection (coordinates 2 v)) +
    A i j (coordinates 2 v, 0) + A j i (coordinates 2 v, 0) -
      (2 / 3 * kr i j) • (∑ k : Axis, A k k) (coordinates 2 v, 0) = _
  simp only [freeProjection_eq hv, sum_apply, hA, Finset.sum_const_zero, smul_zero,
    add_zero, sub_zero]

private theorem fieldRate_free_pair (c : Constants) (r : RateIndex) (v : Amp)
    (hv : X 2 v) (u : Rate) :
    ⟪u, fieldRate c r (coordinates 2 (smoothAmp v), 0)⟫_ℝ =
      ⟪rateValue u, rateValue (fieldRate c r (coordinates 2 v, 0))⟫_ℝ := by
  rcases r with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩
  · exact freeMetric_gradient_pair c (i, j) k hv u
  · simp only [momentumRate_coordinates c i j (smoothAmp_X hv), momentumRate_coordinates c i j hv,
      map_smul]
    rw [real_inner_smul_right u, real_inner_smul_right (rateValue u),
      velocityInput_smoothAmp_pair hv u (tt i j)]
  · change ⟪u, velocityInput sc (freeProjection (coordinates 2 (smoothAmp v)))⟫_ℝ =
      ⟪rateValue u, rateValue (velocityInput sc (freeProjection (coordinates 2 v)))⟫_ℝ
    simpa only [freeProjection_eq hv, freeProjection_eq (smoothAmp_X hv)] using
      (velocityInput_smoothAmp_pair hv u sc)
  · change ⟪u, gradientRate i (positionInput sc (freeProjection (coordinates 2 (smoothAmp v))))⟫_ℝ =
      ⟪rateValue u, rateValue (gradientRate i (positionInput sc (freeProjection (coordinates 2 v))))⟫_ℝ
    simpa only [freeProjection_eq hv, freeProjection_eq (smoothAmp_X hv)] using
      (positionGradientInput_smoothAmp_pair hv u sc i)
  · change ⟪u, gradientRate i (slot (true, none) 0)⟫_ℝ =
      ⟪rateValue u, rateValue (gradientRate i (slot (true, none) 0))⟫_ℝ
    simp only [map_zero, inner_zero_right]
  · change ⟪u, gradientRate i (slot (true, some j) 0)⟫_ℝ =
      ⟪rateValue u, rateValue (gradientRate i (slot (true, some j) 0))⟫_ℝ
    simp only [map_zero, inner_zero_right]

private def fieldMonomial (c : Constants) (k : RateIndex × RateIndex) (z : FieldInput)
    (x : Space3) : ℝ :=
  rateEntry c (fieldValues c z x) k.1 k.2 * rateValue (fieldRate c k.1 z) x *
    rateValue (fieldRate c k.2 z) x

private def FieldMonomialSlope (c : Constants) (k : RateIndex × RateIndex) : Prop :=
  ∃ (a : FieldInput → ℝ) (L : FieldInput → (Phase →L[ℝ] ℝ)),
    AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ L 0 ∧
    ∀ᶠ z in 𝓝 0, Integrable (fieldMonomial c k z) ∧
      a z = (∫ x, fieldMonomial c k z x) ∧
      ∀ v, X 2 v → fderiv ℝ a z (coordinates 2 v, 0) = L z (coordinates 2 (smoothAmp v))

private theorem actionSlope_of_monomials {c : Constants} (B : StationaryEnergy c)
    (hm : ∀ k, FieldMonomialSlope c k) :
    ∃ (a : FieldInput → ℝ) (L : FieldInput → (Phase →L[ℝ] ℝ)),
      AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ L 0 ∧
      (∃ ε > 0, ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε →
        a (coordinates 2 y, p) = B.A (coordinates 2 y, p)) ∧
      (∀ᶠ z in 𝓝 0, ∀ v, X 2 v →
        fderiv ℝ a z (coordinates 2 v, 0) = L z (coordinates 2 (smoothAmp v))) := by
  simp only [FieldMonomialSlope] at hm
  choose aTerm LTerm haTerm hLTerm hTerm using hm
  let a : FieldInput → ℝ := fun z => ∑ k, aTerm k z
  let L : FieldInput → (Phase →L[ℝ] ℝ) := fun z => ∑ k, LTerm k z
  have ha : AnalyticAt ℝ a 0 := Finset.analyticAt_fun_sum Finset.univ fun k _ => haTerm k
  have hL : AnalyticAt ℝ L 0 := Finset.analyticAt_fun_sum Finset.univ fun k _ => hLTerm k
  have hTerms := eventually_all.mpr hTerm
  refine ⟨a, L, ha, hL, ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hTerms
    refine ⟨min r (2 * B.radius), lt_min hr (mul_pos (by norm_num) B.positive), ?_⟩
    intro y p hy hp
    let z : FieldInput := (coordinates 2 y, p)
    let H := baseDensityValues c y (realizeAux p)
    let D := baseDensityRates c y (realizeAux p)
    let T (k : RateIndex × RateIndex) (x : Space3) :=
      rateEntry c (H x) k.1 k.2 * (D x).entry k.1 * (D x).entry k.2
    have hz : dist z 0 < r := by
      rw [dist_zero_right, Prod.norm_def]
      exact (max_le ((coordinates_norm_le_xNorm (hy 2)).trans
        (le_add_of_nonneg_right (norm_nonneg p))) (le_add_of_nonneg_left (Real.sqrt_nonneg _))).trans_lt
        (hp.trans_le (min_le_left _ _))
    have hprod (k : RateIndex × RateIndex) : fieldMonomial c k z =ᵐ[volume] T k := by
      filter_upwards [fieldRate_ae c hy p k.1, fieldRate_ae c hy p k.2] with x h₁ h₂
      unfold fieldMonomial T
      rw [h₁, h₂, fieldValues_eq_baseDensityValues c hy p x]
    have hi (k : RateIndex × RateIndex) : Integrable (T k) := (hball hz k).1.congr (hprod k)
    have he (k : RateIndex × RateIndex) : aTerm k z = ∫ x, T k x :=
      (hball hz k).2.1.trans (integral_congr_ae (hprod k))
    have hexpand (x : Space3) :
        densityRatePair c (H x) (D x) (D x) = ∑ k, T k x := by
      rw [Fintype.sum_prod_type]
      exact densityRatePair_expand c (H x) (D x) (D x)
    rw [B.action_integral y p hy (hp.trans_le (min_le_right _ _))]
    change (∑ k, aTerm k z) = ∫ x, densityRatePair c (H x) (D x) (D x)
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun k _ => hi k]
    exact Finset.sum_congr rfl fun k _ => he k
  · have hDiff : ∀ᶠ z in 𝓝 (0 : FieldInput), ∀ k, DifferentiableAt ℝ (aTerm k) z :=
      eventually_all.mpr fun k => (haTerm k).eventually_analyticAt.mono fun _ h =>
        h.differentiableAt
    filter_upwards [hTerms, hDiff] with z hz hdz v hv
    have hsum : fderiv ℝ a z = ∑ k, fderiv ℝ (aTerm k) z :=
      fderiv_fun_sum (u := Finset.univ) fun k _ => hdz k
    rw [hsum]
    simp only [L, sum_apply]
    exact Finset.sum_congr rfl fun k _ => (hz k).2.2 v hv

/-- On one physical neighborhood the analytic action agrees with the full
action of the stationary energy, and its free derivative is represented by
an analytic dual load tested at the smoothed amplitude. -/
theorem actionSlope {c : Constants} (B : StationaryEnergy c) :
    ∃ (a : FieldInput → ℝ) (L : FieldInput → (Phase →L[ℝ] ℝ)),
      AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ L 0 ∧
      (∃ ε > 0, ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε →
        a (coordinates 2 y, p) = B.A (coordinates 2 y, p)) ∧
      (∀ᶠ z in 𝓝 0, ∀ v, X 2 v →
        fderiv ℝ a z (coordinates 2 v, 0) = L z (coordinates 2 (smoothAmp v))) := by
  apply actionSlope_of_monomials B
  intro k
  obtain ⟨d, hd, hdf⟩ := fieldRateCoefficient_metric_deriv c k.1 k.2
  exact monomialSlope smoothAmp (fieldRate c k.1) (fieldRate c k.2)
    (fun z x => rateEntry c (fieldValues c z x) k.1 k.2) (fieldRateCoefficient c k.1 k.2)
    (freeMetric c) d hd hdf (fieldRate_free_pair c k.1) (fieldRate_free_pair c k.2)
    (freeMetric_pair c)

end QG.Scalar.Geometry.Dirichlet
