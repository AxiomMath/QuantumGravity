import QG.Scalar.Measurements.NullFaces.Flux.FaceMasterRegularCurrent
import QG.Scalar.Measurements.NullFaces.Flux.FaceWardDensity
import QG.Scalar.Measurements.Stations.QuantumFields.StationPatchScale

/-! The exact homogeneous half norm on zero-extended real profiles. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

open scoped InnerProductSpace
attribute [local instance] faceMasterSpeciesCountable faceMasterModeCountable
  faceMasterModeMeasurable faceMasterModeSingleton

variable {B : ℝ} {F G : Profile}

open private completed_real_smul from QG.Scalar.Measurements.Stations.QuantumFields.StationPatchScale

theorem faceSquare_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f)
    (hfin : (∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂μ) < ⊤) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  exact ⟨(hm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg (f t))).mpr hfin⟩

theorem faceSquare_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (h : MemLp f 2 μ) :
    ‖h.toLp _‖^2 = (∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂μ).toReal := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have he : (fun t => ⟪h.toLp _ t,h.toLp _ t⟫_ℝ) =ᵐ[μ] fun t => f t ^ 2 := by
    filter_upwards [h.coeFn_toLp] with t ht
    rw [ht,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [integral_congr_ae he]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => sq_nonneg (f t))
    ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h).1

/-- Counting measure for every real harmonic, with both points on the whole line. -/
def faceHalfMeasure : Measure (ModeIndex × ℝ × ℝ) := Measure.count.prod volume

abbrev FaceHalfSpace := Lp ℝ 2 faceHalfMeasure

def faceHalfDifference (F : Profile) (p : ModeIndex × ℝ × ℝ) : ℝ :=
  Real.sqrt (1/(2*Real.pi)) * ((F p.1 p.2.1 - F p.1 p.2.2)/(p.2.1-p.2.2))

private theorem faceHalfDifference_measurable (hF : completed B F) : Measurable (faceHalfDifference F) := by
  refine measurable_from_prod_countable_right fun j => ?_
  exact measurable_const.mul ((((hF.1 j).1.comp measurable_fst).sub
    ((hF.1 j).1.comp measurable_snd)).div (measurable_fst.sub measurable_snd))

private theorem faceHalfDifference_integral (hF : completed B F) :
    (∫⁻ p, ENNReal.ofReal (faceHalfDifference F p ^ 2) ∂faceHalfMeasure) = halfSq F := by
  rw [faceHalfMeasure,lintegral_prod _ ((faceHalfDifference_measurable hF).pow_const 2).ennreal_ofReal.aemeasurable,
    lintegral_count,halfSq,← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [faceHalfDifference,mul_pow,Real.sq_sqrt (by positivity),ENNReal.ofReal_mul (by positivity)]

theorem faceHalf_memLp (hF : completed B F) : MemLp (faceHalfDifference F) 2 faceHalfMeasure :=
  faceSquare_memLp (faceHalfDifference_measurable hF)
    ((faceHalfDifference_integral hF).trans_lt hF.2.1)

def faceHalf (hF : completed B F) : FaceHalfSpace := (faceHalf_memLp hF).toLp _

theorem faceHalf_norm (hF : completed B F) : ‖faceHalf hF‖ = halfNorm F := by
  have h := faceSquare_norm (faceHalf_memLp hF)
  rw [faceHalfDifference_integral hF] at h
  rw [halfNorm,← h,Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem faceHalf_sub (hF : completed B F) (hG : completed B G) :
    faceHalf (completed_sub_profiles hF hG) = faceHalf hF - faceHalf hG := by
  unfold faceHalf
  rw [← MemLp.toLp_sub]
  apply Lp.ext
  filter_upwards [(faceHalf_memLp (completed_sub_profiles hF hG)).coeFn_toLp,
    ((faceHalf_memLp hF).sub (faceHalf_memLp hG)).coeFn_toLp] with p h₁ h₂
  rw [h₁,h₂]
  simp only [Pi.sub_apply,faceHalfDifference]
  ring

theorem faceHalf_dist (hF : completed B F) (hG : completed B G) :
    dist (faceHalf hF) (faceHalf hG) = halfNorm (F-G) := by
  rw [dist_eq_norm,← faceHalf_sub,faceHalf_norm]

theorem completed_mul_add (hF : completed B F) (hG : completed B G) (a : ℝ) :
    completed B (a • F + G) := by
  simpa only [neg_one_smul,sub_neg_eq_add] using
    completed_sub_profiles (completed_real_smul hF a) (completed_real_smul hG (-1))

theorem faceHalf_mul_add (hF : completed B F) (hG : completed B G) (a : ℝ) :
    faceHalf (completed_mul_add hF hG a) = a • faceHalf hF + faceHalf hG := by
  unfold faceHalf
  rw [← MemLp.toLp_const_smul,← MemLp.toLp_add]
  apply Lp.ext
  filter_upwards [(faceHalf_memLp (completed_mul_add hF hG a)).coeFn_toLp,
    (((faceHalf_memLp hF).const_smul a).add (faceHalf_memLp hG)).coeFn_toLp] with p h₁ h₂
  rw [h₁,h₂]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,faceHalfDifference]
  ring

end QG.Scalar.Measurements.Stations
