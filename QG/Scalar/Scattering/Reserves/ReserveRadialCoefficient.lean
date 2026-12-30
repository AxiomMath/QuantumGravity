import QG.Scalar.Scattering.Reserves.CellProfile
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.Radial.RadialPositionLimit
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

/-! Integrated free decay for the moving rank-one radial read on the
actual occupation log-mass product. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

abbrev reserveBaseMeasure (n : ℕ) : Measure (Space3 × Shell (2+n)) :=
  (volume : Measure Space3).prod (occupationRestMeasure n)

def reserveRadialCoefficient (p : Profile c M ϑ j) (f : Lp ℂ 2 (occupationLogMassProduct n))
    (s : ℝ) (z : Space3 × Shell (2+n)) : ℂ :=
  ∫ y, cis (s * (momentumAt ϑ z.1 y).1) * ((p.value z.1 y : ℂ) * f (z,y))

private theorem reserve_profile_memLp (p : Profile c M ϑ j) (P : Space3) :
    MemLp (fun y => (p.value P y : ℂ)) 2 (volume : Measure ℝ) ∧
      (∫ y, ‖(p.value P y : ℂ)‖^2) ≤ 1 := by
  by_cases hP : eligible c M j P
  · have hp : MemLp (p.value P) 2 volume := (p.normalized P hP).1
    refine ⟨hp.congr_norm (Complex.continuous_ofReal.measurable.comp_aemeasurable
      hp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun y => (Complex.norm_real _).symm), ?_⟩
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using ((p.normalized P hP).2).le
  · simp [p.absent P hP]

private theorem reserveRadialCoefficient_measurable (p : Profile c M ϑ j)
    (f : Lp ℂ 2 (occupationLogMassProduct n)) (s : ℝ) :
    Measurable (reserveRadialCoefficient p f s) := by
  have hE : Measurable (fun u : OccupationLogMassSpace n => (momentumAt ϑ u.1.1 u.2).1) := by
    unfold momentumAt massAt
    fun_prop
  have hC : Measurable (fun u : OccupationLogMassSpace n => cis (s * (momentumAt ϑ u.1.1 u.2).1)) := by
    unfold cis
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hE)))
  have hp := Complex.continuous_ofReal.measurable.comp
    (p.measurable.comp (measurable_fst.fst.prodMk measurable_snd :
      Measurable (fun u : OccupationLogMassSpace n => (u.1.1,u.2))))
  exact (hC.mul (hp.mul (Lp.stronglyMeasurable f).measurable)).stronglyMeasurable.integral_prod_right'.measurable

private theorem reserve_fibre_memLp (f : Lp ℂ 2 (occupationLogMassProduct n)) :
    ∀ᵐ z ∂reserveBaseMeasure n,
      MemLp (fun y : ℝ => f (z,y)) 2 (volume : Measure ℝ) := by
  let _ : IsFiniteMeasure (occupationRestMeasure n) := finite_occupationRestMeasure n
  let _ : SFinite (reserveBaseMeasure n) := Measure.prod.instSFinite
  have hI : Integrable (fun u : OccupationLogMassSpace n => ‖f u‖^2)
      ((reserveBaseMeasure n).prod volume) := (Lp.memLp f).integrable_norm_pow (by decide)
  filter_upwards [hI.prod_right_ae] with z hz
  exact (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable f).measurable.comp
      ((measurable_const (a := z)).prodMk measurable_id)).aestronglyMeasurable)).mpr hz

private theorem reserveRadialCoefficient_bound (p : Profile c M ϑ j)
    (f : Lp ℂ 2 (occupationLogMassProduct n)) (s : ℝ) {z : Space3 × Shell (2+n)}
    (hz : MemLp (fun y : ℝ => f (z,y)) 2 (volume : Measure ℝ)) :
    ‖reserveRadialCoefficient p f s z‖ ≤ Real.sqrt (∫ y : ℝ, ‖f (z,y)‖^2) := by
  have hp := reserve_profile_memLp p z.1
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine (integral_mul_le_sqrt_integral_sq_mul hp.1.norm hz.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp.2) (Real.sqrt_nonneg _)).trans_eq
    (by simp only [Real.sqrt_one, one_mul])

/-- The coefficient against the fixed radial profile at each physical
spatial momentum and rest shape vanishes in transverse product square norm. -/
theorem reserveRadialCoefficient_sq_tendsto (p : Profile c M ϑ j)
    (f : Lp ℂ 2 (occupationLogMassProduct n)) :
    Tendsto (fun s => ∫ z, ‖reserveRadialCoefficient p f s z‖^2 ∂reserveBaseMeasure n)
      (cocompact ℝ) (𝓝 0) := by
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  conv_rhs => rw [← integral_zero (Space3 × Shell (2+n)) ℝ (μ := reserveBaseMeasure n)]
  let G (z : Space3 × Shell (2+n)) := ∫ y : ℝ, ‖f (z,y)‖^2
  have hG : Integrable G (reserveBaseMeasure n) :=
    ((Lp.memLp f).integrable_norm_pow (by decide)).integral_prod_left
  refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG ?_
  · exact Eventually.of_forall fun s =>
      ((reserveRadialCoefficient_measurable p f s).norm.pow_const 2).aestronglyMeasurable
  · refine Eventually.of_forall fun s => (reserve_fibre_memLp f).mono fun z hz => ?_
    change ‖‖reserveRadialCoefficient p f s z‖ ^ 2‖ ≤ ∫ y : ℝ, ‖f (z,y)‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg ‖f _‖)]
    exact pow_le_pow_left₀ (norm_nonneg _) (reserveRadialCoefficient_bound p f s hz) 2
  · refine ae_of_all _ fun z => ?_
    have h := (tendsto_logMass_oscillation ϑ z.1 (fun y => (p.value z.1 y : ℂ) * f (z,y))).norm.pow 2
    simpa only [reserveRadialCoefficient, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h

end QG.Scalar.Scattering
