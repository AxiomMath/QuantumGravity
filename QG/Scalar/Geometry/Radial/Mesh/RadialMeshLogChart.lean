import QG.Scalar.Scattering.LateTime.Waves.PairPolarMeasure
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The exact log-base-two radial density in scalar momentum Lebesgue measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

def radialMeshRadius (x : ℝ) : ℝ := Real.exp (Real.log 2 * x)

def radialMeshLog (r : ℝ) : ℝ := Real.log r / Real.log 2

private theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem radialMeshRadius_log {r : ℝ} (hr : 0 < r) :
    radialMeshRadius (radialMeshLog r) = r := by
  rw [radialMeshRadius, radialMeshLog, show Real.log 2 * (Real.log r / Real.log 2) = Real.log r by
    field_simp [logTwo_pos.ne'], Real.exp_log hr]

theorem radialMeshLog_radius (x : ℝ) : radialMeshLog (radialMeshRadius x) = x := by
  rw [radialMeshRadius, radialMeshLog, Real.log_exp, mul_div_cancel_left₀ _ logTwo_pos.ne']

theorem radialMeshRadius_pos (x : ℝ) : 0 < radialMeshRadius x := Real.exp_pos _

theorem radialMeshRadius_mono : StrictMono radialMeshRadius :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h logTwo_pos)

private theorem radialMeshRadius_deriv (x : ℝ) :
    HasDerivAt radialMeshRadius (Real.log 2 * radialMeshRadius x) x := by
  unfold radialMeshRadius
  simpa only [id, mul_one, mul_comm (Real.exp _) (Real.log 2)] using
    ((hasDerivAt_id x).const_mul (Real.log 2)).exp

def radialMeshBand (a T : ℝ) : Set Space3 :=
  {k | ‖k‖ ∈ Ioc (radialMeshRadius a) (radialMeshRadius (a + T))}

theorem measurableSet_radialMeshBand (a T : ℝ) : MeasurableSet (radialMeshBand a T) :=
  measurable_norm measurableSet_Ioc

def radialMeshLift (T a : ℝ) [Fact (0 < T)] (t : AddCircle T) : ℝ :=
  (AddCircle.measurableEquivIoc T a t).val

theorem radialMeshLift_measurable (T a : ℝ) [Fact (0 < T)] :
    Measurable (radialMeshLift T a) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc T a).measurable

theorem radialMeshLift_mem (T a : ℝ) [Fact (0 < T)] (t : AddCircle T) :
    radialMeshLift T a t ∈ Ioc a (a + T) := (AddCircle.measurableEquivIoc T a t).property

theorem radialMeshLift_coe {T a x : ℝ} [Fact (0 < T)] (hx : x ∈ Ioc a (a + T)) :
    radialMeshLift T a (x : AddCircle T) = x :=
  congrArg Subtype.val (AddCircle.equivIoc_coe_eq hx)

def radialMeshPoint (T a : ℝ) [Fact (0 < T)] (p : Angle × AddCircle T) : Space3 :=
  radialMeshRadius (radialMeshLift T a p.2) • p.1.val

theorem radialMeshPoint_measurable (T a : ℝ) [Fact (0 < T)] :
    Measurable (radialMeshPoint T a) :=
  ((Real.measurable_exp.comp (measurable_const.mul (radialMeshLift_measurable T a))).comp
    measurable_snd).smul measurable_fst.subtype_val

theorem radialMeshPoint_mem (T a : ℝ) [Fact (0 < T)] (p : Angle × AddCircle T) :
    radialMeshPoint T a p ∈ radialMeshBand a T := by
  have hn : ‖p.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
  change ‖radialMeshRadius (radialMeshLift T a p.2) • p.1.val‖ ∈
    Ioc (radialMeshRadius a) (radialMeshRadius (a + T))
  rw [norm_smul, Real.norm_of_nonneg (radialMeshRadius_pos _).le, hn, mul_one]
  exact ⟨radialMeshRadius_mono (radialMeshLift_mem T a p.2).1,
    radialMeshRadius_mono.monotone (radialMeshLift_mem T a p.2).2⟩

def radialMeshDensity (T : ℝ) (x : ℝ) : ℝ :=
  T * Real.log 2 * radialMeshRadius x ^ 3

theorem radialMeshDensity_pos {T : ℝ} [hT : Fact (0 < T)] (x : ℝ) :
    0 < radialMeshDensity T x :=
  mul_pos (mul_pos hT.out logTwo_pos) (pow_pos (radialMeshRadius_pos _) _)

theorem radialMeshDensity_measurable (T : ℝ) : Measurable (radialMeshDensity T) := by
  unfold radialMeshDensity radialMeshRadius
  fun_prop

/-- Radial logarithmic coordinates with normalized Haar measure have density
`T log(2) · r³` for the original Lebesgue measure on the annulus. -/
theorem radialMesh_lintegral {T a : ℝ} [hT : Fact (0 < T)]
    {f : Space3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ k in radialMeshBand a T, f k) =
      ∫⁻ p, ENNReal.ofReal (radialMeshDensity T (radialMeshLift T a p.2)) *
          f (radialMeshPoint T a p) ∂solid.prod (AddCircle.haarAddCircle : Measure (AddCircle T)) := by
  rw [← lintegral_indicator (measurableSet_radialMeshBand a T),
    QG.Scalar.Scattering.lintegral_momentum_polar (hf.indicator (measurableSet_radialMeshBand a T))]
  have hF : Measurable (fun p : Angle × AddCircle T =>
      ENNReal.ofReal (radialMeshDensity T (radialMeshLift T a p.2)) * f (radialMeshPoint T a p)) :=
    (ENNReal.measurable_ofReal.comp ((radialMeshDensity_measurable T).comp
      ((radialMeshLift_measurable T a).comp measurable_snd))).mul (hf.comp (radialMeshPoint_measurable T a))
  rw [lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun n => ?_
  let D := Ioc (radialMeshRadius a) (radialMeshRadius (a + T))
  let G (ρ : ℝ) := ENNReal.ofReal (ρ ^ 2) * f (ρ • n.val)
  have hD : D ⊆ Ioi 0 := fun x hx => (radialMeshRadius_pos a).trans hx.1
  have hangle : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hI : (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 2) *
      (radialMeshBand a T).indicator f (ρ • n.val)) = ∫⁻ ρ in D, G ρ := by
    have hEq : (fun ρ : ℝ => ENNReal.ofReal (ρ ^ 2) *
        (radialMeshBand a T).indicator f (ρ • n.val)) =ᵐ[volume.restrict (Ioi 0)]
        D.indicator G := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hnorm : ‖ρ • n.val‖ = ρ := by
        rw [norm_smul, Real.norm_of_nonneg hρ.le, hangle, mul_one]
      simp only [Set.indicator_apply, radialMeshBand, G, D]
      split <;> simp_all
    rw [lintegral_congr_ae hEq, lintegral_indicator (show MeasurableSet D from measurableSet_Ioc),
      Measure.restrict_restrict_of_subset hD]
  rw [hI]
  have himage : radialMeshRadius '' Ioc a (a + T) = D :=
    ContinuousOn.image_Ioc_of_strictMonoOn (le_add_of_nonneg_right hT.out.le)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      (radialMeshRadius_mono.strictMonoOn (Icc a (a + T)))
  rw [← himage, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc
    (fun x _ => (radialMeshRadius_deriv x).hasDerivWithinAt) (radialMeshRadius_mono.monotone.monotoneOn (Ioc a (a + T))) G]
  let H (t : AddCircle T) :=
    ENNReal.ofReal (Real.log 2 * radialMeshRadius (radialMeshLift T a t) ^ 3) *
      f (radialMeshPoint T a (n,t))
  have hH : Measurable H := by
    refine (ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)).mul
      (hf.comp ((radialMeshPoint_measurable T a).comp (measurable_const.prodMk measurable_id)))
    exact ((Real.measurable_exp.comp
      (measurable_const.mul (radialMeshLift_measurable T a))).pow_const 3)
  calc
    _ = ∫⁻ x in Ioc a (a + T), H (x : AddCircle T) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp only [H, G, radialMeshPoint, radialMeshLift_coe hx, ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (mul_nonneg logTwo_pos.le (radialMeshRadius_pos x).le)]
      ring_nf
    _ = ∫⁻ t : AddCircle T, H t := AddCircle.lintegral_preimage T a H
    _ = ∫⁻ t : AddCircle T, ENNReal.ofReal T * H t ∂AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure, lintegral_const_mul _ hH, smul_eq_mul]
    _ = _ := by
      apply lintegral_congr
      intro t
      dsimp [H, radialMeshDensity]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hT.out.le]
      ring_nf


/-- The log chart pushes forward the weighted product measure to Fourier
Lebesgue measure restricted to the annulus. -/
theorem radialMesh_measurePreserving (T a : ℝ) [Fact (0 < T)] :
    MeasurePreserving (radialMeshPoint T a)
      ((solid.prod (AddCircle.haarAddCircle : Measure (AddCircle T))).withDensity
        (fun p => ENNReal.ofReal (radialMeshDensity T (radialMeshLift T a p.2))))
      (volume.restrict (radialMeshBand a T)) := by
  refine ⟨radialMeshPoint_measurable T a, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply (radialMeshPoint_measurable T a) hE,
    withDensity_apply _ (radialMeshPoint_measurable T a hE)]
  have h := radialMesh_lintegral (T := T) (a := a)
    (f := E.indicator (fun _ : Space3 => (1 : ℝ≥0∞))) (measurable_const.indicator hE)
  rw [lintegral_indicator hE, lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  rw [← lintegral_indicator (radialMeshPoint_measurable T a hE), h]
  apply lintegral_congr
  intro p
  by_cases hp : radialMeshPoint T a p ∈ E
  · rw [Set.indicator_of_mem hp, mul_one]
    exact Set.indicator_of_mem (show p ∈ radialMeshPoint T a ⁻¹' E from hp) _
  · rw [Set.indicator_of_notMem hp, mul_zero]
    exact Set.indicator_of_notMem (show p ∉ radialMeshPoint T a ⁻¹' E from hp) _

/-- Integrable complex and real functions use the same radial Jacobian. -/
theorem radialMesh_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T a : ℝ} [Fact (0 < T)] {f : Space3 → E} (hf : StronglyMeasurable f) :
    (∫ k in radialMeshBand a T, f k) =
      ∫ p, radialMeshDensity T (radialMeshLift T a p.2) • f (radialMeshPoint T a p)
        ∂solid.prod (AddCircle.haarAddCircle : Measure (AddCircle T)) := by
  let d (p : Angle × AddCircle T) :=
    (radialMeshDensity T (radialMeshLift T a p.2)).toNNReal
  have hd : Measurable d := ((radialMeshDensity_measurable T).comp
    ((radialMeshLift_measurable T a).comp measurable_snd)).real_toNNReal
  have h := radialMesh_measurePreserving T a
  change MeasurePreserving (radialMeshPoint T a)
    ((solid.prod AddCircle.haarAddCircle).withDensity (fun p => (d p : ℝ≥0∞))) _ at h
  rw [← h.map_eq, integral_map_of_stronglyMeasurable h.measurable hf,
    integral_withDensity_eq_integral_smul hd]
  apply integral_congr_ae
  exact .of_forall fun p => by
    change ((d p : ℝ) • f (radialMeshPoint T a p)) = _
    dsimp only [d]
    rw [Real.coe_toNNReal _ (radialMeshDensity_pos _).le]

end QG.Scalar.Geometry
