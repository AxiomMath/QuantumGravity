import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceProjection
import QG.Scalar.Scattering.Delay.DelayPairPosition
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.Radial.RadialPrincipalValue

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Scattering.ReferencePair
open ScalarModel Canonical.RadialDelay Canonical.CellFrame
open ReferenceFibre (lpNormSq lpSlices)

variable {c : Constants} {M : UpperMesh} {x : Realized c} {massFloor high : ℝ}

private def oscillatoryInput (r : Reference x M massFloor high) (v : x.H.E)
    (z : Space3 × Space3) : ℂ :=
  ((field r).value z : ℂ) * pairWave x v z

private theorem oscillatoryInput_measurable (r : Reference x M massFloor high) (v : x.H.E) :
    Measurable (oscillatoryInput r v) :=
  (Complex.continuous_ofReal.measurable.comp (field r).measurable).mul
    (Lp.stronglyMeasurable (pairWave x v)).measurable

private theorem wave_phase (t : ℝ) (v : x.H.E) :
    ∀ᵐ z ∂pairVolume, pairWave x (x.F.free t v) z =
      cis (-(t * (‖z.2‖ + ‖z.1 - z.2‖))) * pairWave x v z := by
  have hf := fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar t) 2 v
  filter_upwards [pairWave_ae x (x.F.free t v), pairWave_ae x v,
    chart_preserving.quasiMeasurePreserving.ae hf] with z h₁ h₂ h₃
  change x.F.wave 2 (x.F.free t v) (pairChart z) =
    forward c.hbar t (freeTotal c.hbar (pairChart z)).1 • x.F.wave 2 v (pairChart z) at h₃
  rw [h₁, h₂, congrFun h₃ scalarSpin, Pi.smul_apply, smul_eq_mul]
  congr 1
  have he : t * (freeTotal c.hbar (pairChart z)).1 / c.hbar =
      t * (‖z.2‖ + ‖z.1 - z.2‖) := by
    rcases z with ⟨P,q⟩
    simp only [chart_apply, delayCartesianPair, freeTotal, Fin.sum_univ_two, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [c.quantum.ne']
  simp only [cis, forward, he, Complex.ofReal_neg, neg_mul, mul_neg]

private theorem phase_read (r : Reference x M massFloor high) (v : x.H.E) (t : ℝ) :
    ∀ᵐ P : Space3 ∂volume, read r (x.F.free t v) P =
      delayPartialPosition (oscillatoryInput r v) t P 0 := by
  filter_upwards [(field r).read_ae (pairWave x (x.F.free t v)),
    Measure.ae_ae_of_ae_prod (wave_phase t v)] with P h₁ h₂
  change (field r).read (pairWave x (x.F.free t v)) P = _
  rw [h₁, ReferenceFibre.Profile.readValue, delayPartialPosition]
  apply integral_congr_ae
  filter_upwards [h₂] with q hq
  change _ * pairWave x (x.F.free t v) (P,q) = _
  rw [hq]
  simp only [inner_zero_right, mul_zero, show cis 0 = 1 by simp [cis], one_mul, oscillatoryInput]
  ring

/-- The coefficient of the normalized Cartesian pair reference disperses
strongly in the spatial-momentum square norm. -/
theorem read_free_tendsto (r : Reference x M massFloor high) (v : x.H.E) :
    Tendsto (fun t => read r (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  let f := pairWave x v
  let G (P : Space3) := ∫ q : Space3, ‖f (P,q)‖ ^ 2
  have hG : Integrable G := ((Lp.memLp f).integrable_norm_pow (by decide)).integral_prod_left
  let F := oscillatoryInput r v
  let A (t : ℝ) (P : Space3) := delayPartialPosition F t P 0
  let ϑ := radialCutoff c.mass (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity))
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have hAm (t : ℝ) : Measurable (A t) := by
    have hp : Measurable (fun z : Space3 × Space3 => -(t * (‖z.2‖ + ‖z.1 - z.2‖))) := by
      fun_prop
    have hcis : Measurable (fun z : Space3 × Space3 => cis (-(t * (‖z.2‖ + ‖z.1 - z.2‖)))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hp))
    simpa only [A, delayPartialPosition, inner_zero_right, mul_zero,
      show cis 0 = 1 by simp [cis], one_mul, F, Pi.mul_apply] using
      (hcis.mul (oscillatoryInput_measurable r v)).stronglyMeasurable.integral_prod_right'.measurable
  have hdom (t : ℝ) : ∀ᵐ P : Space3 ∂volume, ‖A t P‖ ^ 2 ≤ G P := by
    filter_upwards [lpSlices f] with P hP
    have hb : ‖A t P‖ ≤ Real.sqrt (G P) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul,
        F, oscillatoryInput]
      have h := integral_mul_le_sqrt_integral_sq_mul ((field r).value_l2_complex P).norm hP.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have ht := Real.sqrt_le_sqrt ((field r).bound P)
      rw [Real.sqrt_one] at ht
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact h.trans (by simpa only [G, one_mul] using
        mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (G P)))
    rw [← Real.sq_sqrt (show 0 ≤ G P from integral_nonneg fun _ => sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hAz : ∀ᵐ P : Space3 ∂volume, Tendsto (fun t => A t P) (cocompact ℝ) (𝓝 0) := by
    filter_upwards [lpSlices f, ae_delayCartesianPair_timelike] with P hP htime
    have hi : Integrable (fun q : Space3 => F (P,q)) :=
      ((field r).value_l2_complex P).integrable_mul hP
    have h := relativePairPosition_tendsto ϑ P
      (delayPartialPosition_eq_radial ϑ (oscillatoryInput_measurable r v) 0 P 0 htime hi).1 0
    refine h.congr fun t => ?_
    exact (delayPartialPosition_eq_radial ϑ (oscillatoryInput_measurable r v) t P 0 htime hi).2.symm
  have hlim : Tendsto (fun t => ∫ P : Space3, ‖A t P‖ ^ 2) (cocompact ℝ) (𝓝 0) := by
    conv_rhs => rw [← integral_zero Space3 ℝ (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG ?_
    · exact Eventually.of_forall fun t => ((hAm t).norm.pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall fun t => (hdom t).mono fun _ h => by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h
    · exact hAz.mono fun _ h => by
        simpa using h.norm.pow 2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hsq : Tendsto (fun t => Real.sqrt (∫ P : Space3, ‖A t P‖ ^ 2)) (cocompact ℝ) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hlim.sqrt
  refine hsq.congr fun t => ?_
  change Real.sqrt (∫ P : Space3, ‖A t P‖ ^ 2) = ‖read r (x.F.free t v)‖
  have he : (∫ P : Space3, ‖A t P‖ ^ 2) = ‖read r (x.F.free t v)‖ ^ 2 := by
    rw [lpNormSq]
    exact integral_congr_ae ((phase_read r v t).mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h.symm)
  rw [he, Real.sqrt_sq (norm_nonneg _)]

/-- The physical pair projection decays on every free Fock orbit at both ends. -/
theorem Pb_decay (r : Reference x M massFloor high) : decaysOnFree x (Pb r) := by
  intro out v
  have h := (read r).adjoint.continuous.tendsto 0 |>.comp (read_free_tendsto r v)
  have h' : Tendsto (fun t => Pb r (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
    change Tendsto ((read r).adjoint ∘ fun t => read r (x.F.free t v)) (cocompact ℝ) (𝓝 0)
    simpa only [map_zero] using h
  cases out
  · exact h'.mono_left atBot_le_cocompact
  · exact h'.mono_left atTop_le_cocompact

end QG.Scalar.Scattering.ReferencePair
