import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureLayerCake
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRadialIntervals
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Exact positive-frequency measure and the reflected Tomita band. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E]

/-- The scalar momentum law of an amplitude represented as √p times the
radial profile. The argument includes the physical factor √(2/ℏ). -/
def areaEnclosureRadialLaw (f : ℝ → E) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun p => ENNReal.ofReal (p * ‖f p‖^2)

theorem areaEnclosureRadialLaw_band {f : ℝ → E} (hf : Continuous f)
    {a b : ℝ} (ha : 0 ≤ a) :
    areaEnclosureRadialLaw f (Ioc a b) = ENNReal.ofReal (areaRadialNorm f a b)^2 := by
  have hSub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_lt hx.1
  have hInt : IntegrableOn (fun p : ℝ => p * ‖f p‖^2) (Ioc a b) :=
    ((continuous_id.mul (hf.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hNon : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun p : ℝ => p * ‖f p‖^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    exact mul_nonneg (ha.trans hp.1.le) (sq_nonneg _)
  have hAbs : (∫ p in Icc a b, |p| * ‖f p‖^2) = ∫ p in Ioc a b, p * ‖f p‖^2 := by
    rw [integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    rw [abs_of_nonneg (ha.trans hp.1.le)]
  rw [areaEnclosureRadialLaw, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict_of_subset hSub, ← ofReal_integral_eq_lintegral_ofReal hInt hNon,
    areaRadialNorm, hAbs, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg_of_ae hNon)]

theorem areaEnclosureRadialLaw_low (f : ℝ → E) (T : ℝ) :
    areaEnclosureRadialLaw f (Iic T) = areaEnclosureRadialLaw f (Ioc 0 T) := by
  unfold areaEnclosureRadialLaw
  rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_restrict_of_subset (show Ioc 0 T ⊆ Ioi (0 : ℝ) from fun _ h => h.1)]
  congr 2
  ext p
  simp [and_comm]

variable {H : Hilbert}

open private areaEnclosureLaw_event from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureLayerCake

/-- The norm of an actual spectral projection on a positive band is the exact
weighted radial norm, whenever the scalar law is supplied by this amplitude. -/
theorem areaEnclosureRadialProjection_band (P : Spectrum H) (v : H.E)
    {f : ℝ → E} (hf : Continuous f) (hLaw : P.law v = areaEnclosureRadialLaw f)
    {a b : ℝ} (ha : 0 ≤ a) :
    ‖P.P (Ioc a b) v‖ = areaRadialNorm f a b := by
  have h := areaEnclosureLaw_event P v (s := Ioc a b) measurableSet_Ioc
  rw [hLaw, areaEnclosureRadialLaw_band hf ha, ← ENNReal.ofReal_pow (areaRadialNorm_nonneg f a b)] at h
  have hs := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (areaRadialNorm_nonneg f a b)).mp hs

/-- The positive-frequency low projection uses the closed upper cut. The atom
at zero vanishes under the specified Lebesgue density. -/
theorem areaEnclosureRadialProjection_low (P : Spectrum H) (v : H.E)
    {f : ℝ → E} (hf : Continuous f) (hLaw : P.law v = areaEnclosureRadialLaw f)
    (T : ℝ) :
    ‖P.P (Iic T) v‖ = areaRadialNorm f 0 T := by
  have h := areaEnclosureLaw_event P v (s := Iic T) measurableSet_Iic
  rw [hLaw, areaEnclosureRadialLaw_low, areaEnclosureRadialLaw_band hf le_rfl,
    ← ENNReal.ofReal_pow (areaRadialNorm_nonneg f 0 T)] at h
  have hs := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (areaRadialNorm_nonneg f 0 T)).mp hs

/-- Reflection retains the exact |p| dp density. The input equality is the
pointwise norm equality from angular conjugation of the Tomita profile. -/
theorem areaEnclosureRadialNorm_reflect {f g : ℝ → E} (hfg : ∀ p : ℝ, ‖g p‖ = ‖f (-p)‖)
    {R : ℝ} (hR : 0 ≤ R) :
    areaRadialNorm f (-(2*R)) (-R) = areaRadialNorm g R (2*R) := by
  have hEnd : R ≤ 2*R := by linarith
  have hNeg : -(2*R) ≤ -R := neg_le_neg hEnd
  have h := intervalIntegral.integral_comp_neg
    (f := fun p : ℝ => |p| * ‖f p‖^2) (a := R) (b := 2*R)
  rw [intervalIntegral.integral_of_le hEnd, intervalIntegral.integral_of_le hNeg,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  unfold areaRadialNorm
  simpa only [abs_neg, hfg] using congrArg Real.sqrt h.symm

end QG.Scalar.Laboratory
