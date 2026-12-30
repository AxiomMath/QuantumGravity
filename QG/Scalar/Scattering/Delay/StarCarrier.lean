import QG.Scalar.Scattering.Radial.RadialPVFixed

/-! The globally bounded scalar realization of the exact star-width kernel. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff SchwartzMap ENNReal
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

private def localFrozen (ϑ : Cutoff) (k : ℤ) :
    StarFibre volume →L[ℂ] StarFibre (starStripMeasure k) :=
  starFibreRestrict Measure.restrict_le_self ∘L
    radialFourierOperator ϑ (starStripWidth k) ∘L starStripMul ϑ k

private theorem strip_measure_le_input (k : ℤ) : starStripMeasure k ≤ starStripInputMeasure k :=
  Measure.restrict_mono (starStrip_subset_input k) le_rfl

private def localCorrection (ϑ : Cutoff) (k : ℤ) :
    StarFibre volume →L[ℂ] StarFibre (starStripMeasure k) :=
  starFibreRestrict (strip_measure_le_input k) ∘L
    (starStripKernel ϑ k).operator (starStripInputMeasure k) ∘L
      starFibreRestrict Measure.restrict_le_self

private def starLocal (ϑ : Cutoff) (k : ℤ) :
    StarFibre volume →L[ℂ] StarFibre (starStripMeasure k) :=
  localFrozen ϑ k + localCorrection ϑ k

def starLocalBound (ϑ : Cutoff) : ℝ := radialMultiplierBound ϑ + starStripSchurBound ϑ

private theorem starLocalBound_nonneg (ϑ : Cutoff) : 0 ≤ starLocalBound ϑ :=
  add_nonneg (radialMultiplierBound_nonneg ϑ) (starStripSchurBound_nonneg ϑ)

private theorem localFrozen_norm (ϑ : Cutoff) (k : ℤ) (u : StarFibre volume) :
    ‖localFrozen ϑ k u‖ ≤ radialMultiplierBound ϑ *
      ‖starFibreRestrict (μ := starStripInputMeasure k) Measure.restrict_le_self u‖ := by
  refine (starFibreRestrict_norm_le (μ := starStripMeasure k) Measure.restrict_le_self _).trans ?_
  refine ((radialFourierOperator ϑ (starStripWidth k)).le_opNorm _).trans ?_
  exact mul_le_mul (radialFourierOperator_norm_le ϑ _)
    (starStripMul_norm_le ϑ k u) (norm_nonneg _) (radialMultiplierBound_nonneg ϑ)

private theorem localCorrection_norm (ϑ : Cutoff) (k : ℤ) (u : StarFibre volume) :
    ‖localCorrection ϑ k u‖ ≤ starStripSchurBound ϑ *
      ‖starFibreRestrict (μ := starStripInputMeasure k) Measure.restrict_le_self u‖ := by
  refine (starFibreRestrict_norm_le (strip_measure_le_input k) _).trans ?_
  refine (((starStripKernel ϑ k).operator _).le_opNorm _).trans ?_
  exact mul_le_mul_of_nonneg_right (starStripKernel_norm_le ϑ k) (norm_nonneg _)

private theorem starLocal_mass (ϑ : Cutoff) (k : ℤ) (u : StarFibre volume) :
    starMass (starStripMeasure k) (starLocal ϑ k u) ≤
      ENNReal.ofReal (starLocalBound ϑ ^ 2) * starMass (starStripInputMeasure k) u := by
  let R := starFibreRestrict (μ := starStripInputMeasure k) Measure.restrict_le_self u
  have hR : starMass (starStripInputMeasure k) R = starMass (starStripInputMeasure k) u :=
    lintegral_congr_ae ((starFibreRestrict_ae Measure.restrict_le_self u).mono fun _ hx =>
      congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hx)
  have hnorm : ‖starLocal ϑ k u‖ ≤ starLocalBound ϑ * ‖R‖ := by
    change ‖localFrozen ϑ k u + localCorrection ϑ k u‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add (localFrozen_norm ϑ k u)
      (localCorrection_norm ϑ k u)).trans_eq (add_mul _ _ _).symm)
  rw [starMass_eq, ← hR, starMass_eq, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)

/-- Global scalar star-width operator on Lebesgue (L^2) of log mass. -/
def starRadialOperator (ϑ : Cutoff) : StarFibre volume →L[ℂ] StarFibre volume :=
  starStripAssemble (starLocal ϑ) (starLocalBound ϑ)
    (starLocalBound_nonneg ϑ) (starLocal_mass ϑ)

theorem starRadialOperator_norm_le (ϑ : Cutoff) :
    ‖starRadialOperator ϑ‖ ≤ Real.sqrt 3 * starLocalBound ϑ :=
  starStripAssemble_norm_le (starLocal ϑ) (starLocalBound ϑ)
    (starLocalBound_nonneg ϑ) (starLocal_mass ϑ)

private theorem stripDifference_zero_outside (ϑ : Cutoff) (k : ℤ) (x y : ℝ)
    (hx : x ∈ starStrip k) (hy : y ∉ starStripInput k) :
    starStripDifference ϑ k x y = 0 :=
  starStripDifference_zero_of_far ϑ (le_of_not_gt fun h => hy (starStripInput_mem_of_near hx h))

private theorem localCorrection_ae (ϑ : Cutoff) (k : ℤ) (u : StarFibre volume) :
    localCorrection ϑ k u =ᵐ[starStripMeasure k] fun x =>
      ∫ y, (starStripDifference ϑ k x y : ℂ) * u y := by
  let U := starFibreRestrict (μ := starStripInputMeasure k) Measure.restrict_le_self u
  let K := starStripKernel ϑ k
  let O := K.operator (starStripInputMeasure k) U
  have hu : U =ᵐ[starStripInputMeasure k] u := starFibreRestrict_ae Measure.restrict_le_self u
  have hact := K.act_congr_ae (starStripInputMeasure k) hu
  filter_upwards [starFibreRestrict_ae (strip_measure_le_input k) O,
    (K.operator_ae_eq (starStripInputMeasure k) U).filter_mono (ae_mono (strip_measure_le_input k)),
    ae_restrict_mem measurableSet_Ico] with x h₁ h₂ hx
  change localCorrection ϑ k u x = O x at h₁
  rw [h₁, h₂, hact]
  change (∫ y in starStripInput k, (starStripDifference ϑ k x y : ℂ) * u y) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  simp [stripDifference_zero_outside ϑ k x y hx hy]

private theorem stripDifference_principal (ϑ : Cutoff) (k : ℤ) (g : ℝ → ℂ) (x : ℝ) :
    Tendsto (fun ε => ∫ y in excision x ε, (starStripDifference ϑ k x y : ℂ) * g y)
      (𝓝[>] 0) (𝓝 (∫ y, (starStripDifference ϑ k x y : ℂ) * g y)) := by
  obtain ⟨_, η, _, hη, h⟩ := starStripDifference_annulus ϑ
  refine tendsto_const_nhds.congr' ?_
  have hp : 0 < η * starStripWidth k := mul_pos hη (starStripWidth_valid k).1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with ε hε
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hh : |x - y| < η * starStripWidth k :=
    (le_of_not_gt (show ¬ε < |x - y| from hy)).trans_lt hε
  rw [(h k x y).2.1 hh, Complex.ofReal_zero, zero_mul]

private theorem localFrozen_principal_L2 (ϑ : Cutoff) (k : ℤ) (u : StarFibre volume) :
    ∀ᵐ x ∂starStripMeasure k, Tendsto (fun ε => ∫ y in excision x ε,
      (kernel ϑ (some (starStripWidth k)) x y : ℂ) * u y)
      (𝓝[>] 0) (𝓝 (localFrozen ϑ k u x)) := by
  let w := starStripWidth k
  let v := starStripMul ϑ k u
  have hw : WidthValid (some w) := starStripWidth_valid k
  have hpr := radialFourierOperator_principal ϑ hw v
  have hread := starFibreRestrict_ae (μ := starStripMeasure k) Measure.restrict_le_self
    (radialFourierOperator ϑ w v)
  filter_upwards [hpr.filter_mono (ae_mono Measure.restrict_le_self), hread,
    ae_restrict_mem measurableSet_Ico] with x hx hreadx hs
  change localFrozen ϑ k u x = radialFourierOperator ϑ w v x at hreadx
  rw [hreadx]
  refine hx.congr' (Eventually.of_forall fun ε => integral_congr_ae ?_)
  filter_upwards [(starStripMul_ae ϑ k u).filter_mono (ae_mono Measure.restrict_le_self)] with y hy
  rw [hy, ← mul_assoc, ← Complex.ofReal_mul, kernel_mul_starStripCutoff ϑ hw hs]

/-- The exact symmetric star-width excisions converge almost everywhere for
every complex Lebesgue log-mass column in (L^2). -/
theorem starRadialOperator_principal_L2 (ϑ : Cutoff) (u : StarFibre volume) :
    ∀ᵐ x : ℝ ∂volume, Tendsto (fun ε => ∫ y in excision x ε,
      (kernel ϑ none x y : ℂ) * u y) (𝓝[>] 0) (𝓝 (starRadialOperator ϑ u x)) := by
  apply (starStrip_ae_forall_iff _).mpr
  intro k
  have ha := starStripAssemble_ae (starLocal ϑ) (starLocalBound ϑ)
    (starLocalBound_nonneg ϑ) (starLocal_mass ϑ) u k
  filter_upwards [ha, localFrozen_principal_L2 ϑ k u, localCorrection_ae ϑ k u,
    Lp.coeFn_add (localFrozen ϑ k u) (localCorrection ϑ k u), ae_restrict_mem measurableSet_Ico]
    with x h₁ h₂ h₃ h₄ hx
  change starRadialOperator ϑ u x = starLocal ϑ k u x at h₁
  have h₄' : starLocal ϑ k u x = localFrozen ϑ k u x + localCorrection ϑ k u x := h₄
  rw [h₁, h₄', h₃]
  refine (h₂.add (stripDifference_principal ϑ k u x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  have hf := radialSlice_integrable_L2 ϑ (starStripWidth_valid k) u x hε
  have hs := radialSlice_integrable_L2 ϑ (w := none) trivial u x hε
  have hreg : IntegrableOn (fun y => (starStripDifference ϑ k x y : ℂ) * u y) (excision x ε) := by
    refine (hs.sub hf).congr (Eventually.of_forall fun y => ?_)
    change (kernel ϑ none x y : ℂ) * u y - (kernel ϑ (some (starStripWidth k)) x y : ℂ) * u y =
      (starStripDifference ϑ k x y : ℂ) * u y
    rw [starStripDifference, indicator_of_mem hx, Complex.ofReal_sub, sub_mul]
  rw [← integral_add hf hreg]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  rw [starStripDifference, indicator_of_mem hx, Complex.ofReal_sub]
  ring

/-- On Schwartz inputs the global operator agrees with the actual canonical
star-width excision limit. The same cutoff and symmetric width occur in the
integrand and the assembled scalar operator. -/
theorem starRadialOperator_principal_on_schwartz (ϑ : Cutoff) (g : 𝓢(ℝ, ℂ)) :
    ∀ᵐ x : ℝ ∂volume, Tendsto (fun ε => ∫ y in excision x ε,
      (kernel ϑ none x y : ℂ) * g y) (𝓝[>] 0)
      (𝓝 (starRadialOperator ϑ (g.toLp 2 volume) x)) := by
  filter_upwards [starRadialOperator_principal_L2 ϑ (g.toLp 2 volume)] with x hx
  refine hx.congr' (Eventually.of_forall fun ε => integral_congr_ae ?_)
  filter_upwards [(g.coeFn_toLp 2 volume).filter_mono (ae_mono Measure.restrict_le_self)]
    with y hy
  rw [hy]

/-- The bounded operator extends the already identified compact smooth
scalar star core. -/
theorem starRadialOperator_core (ϑ : Cutoff) (v : Space3) {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ y ∉ Ioo a b, f y = 0) (t : ℝ) :
    starRadialOperator ϑ ((freeRadialSchwartz ϑ v t hf hs).toLp 2 volume) =
      starRadialOnCore ϑ v hf hs t := by
  apply Lp.ext
  filter_upwards [starRadialOperator_principal_on_schwartz ϑ (freeRadialSchwartz ϑ v t hf hs),
    starRadialOnCore_principal ϑ v hf hs t] with x h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

/-- Both signed free limits for the exact star transform on the whole scalar fibre. -/
theorem starRadialOperator_free_conjugates (ϑ : Cutoff) (v : Space3) (outgoing : Bool)
    (u : StarFibre volume) :
    Tendsto (fun t => freeRadialPhase ϑ v (-t) (starRadialOperator ϑ (freeRadialPhase ϑ v t u)))
      (if outgoing then atTop else atBot)
      (𝓝 ((if outgoing then Complex.I else -Complex.I) • u)) :=
  starRadialOperator_free_conjugates_of_agreement ϑ v (starRadialOperator ϑ)
    (starRadialOperator_core ϑ v) outgoing u


end QG.Scalar.Scattering
