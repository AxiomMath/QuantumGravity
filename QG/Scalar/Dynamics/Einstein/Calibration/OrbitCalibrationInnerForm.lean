import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCross
import QG.Scalar.Fields.Operators.LabelDual

/-! The localized inner calibration form and its dependence on the centre. -/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open Boson.TensorTests (measurable_screenCoordinate)
open private orbitPairWave from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCross
open private responseCalibrationChi_measurable from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

set_option autoImplicit false

/-- The localized real pairing descends to a bilinear form on the physical
screen space. -/
def orbitInnerForm {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ) (b : Space3) :
    screenSpace →ₗ[ℝ] screenSpace →ₗ[ℝ] ℝ := by
  let F (v w : screenSpace) := orbitInnerPair t ℓ (frameRep v) (frameRep w) b
  have hAdd (v w u : screenSpace) : F (v + w) u = F v u + F w u :=
    (orbit_inner_pair_congr t ℓ (frameRep_add (v : RealFrameAmbient) (w : RealFrameAmbient))
      EventuallyEq.rfl b).trans
      (orbit_inner_pair_add_left t hℓ (screen_valid v) (screen_valid w) (screen_valid u) b)
  have hSmul (a : ℝ) (v w : screenSpace) : F (a • v) w = a • F v w := by
    have hRep : frameRep (a • v : screenSpace) =ᵐ[volume] a • frameRep v := by
      change frameRep ((a : ℂ) • (v : RealFrameAmbient)) =ᵐ[volume] a • frameRep v
      simpa only [Complex.coe_smul] using frameRep_smul (a : ℂ) (v : RealFrameAmbient)
    exact (orbit_inner_pair_congr t ℓ hRep EventuallyEq.rfl b).trans
      (orbit_inner_pair_smul_left t ℓ a (frameRep v) (frameRep w) b)
  have hSymm (v w : screenSpace) : F v w = F w v :=
    orbit_inner_pair_symm t ℓ (frameRep v) (frameRep w) b
  refine LinearMap.mk₂ ℝ F hAdd hSmul ?_ ?_
  · intro v w u
    rw [hSymm v (w + u), hAdd, hSymm w v, hSymm u v]
  · intro a v w
    rw [hSymm v (a • w), hSmul, hSymm w v]

@[simp] theorem orbitInnerForm_apply {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (b : Space3) (v w : screenSpace) :
    orbitInnerForm t hℓ b v w = orbitInnerPair t ℓ (frameRep v) (frameRep w) b := rfl

private theorem orbitPairKernel_measurable (ℓ : ℝ) :
    Measurable (fun x : (Space3 × Space3) × Space3 => trialWindowKernel (patch ℓ) x.1.1 x.1.2 x.2) := by
  have hInner : Measurable (fun x : (Space3 × Space3) × Space3 => ⟪x.1.1,x.2 - x.1.2⟫_ℝ) :=
    measurable_fst.fst.inner (measurable_snd.sub measurable_fst.snd)
  have hPhase : Measurable (fun x : (Space3 × Space3) × Space3 => cis ⟪x.1.1,x.2 - x.1.2⟫_ℝ) := by
    unfold cis
    exact ((Complex.measurable_ofReal.comp hInner).const_mul Complex.I).cexp
  have hFixed : Measurable
      (fun x : (Space3 × Space3) × Space3 => trialWindowKernel (patch ℓ) 0 x.1.2 x.2) := by
    have hArgs : Measurable (fun x : (Space3 × Space3) × Space3 => (x.1.2, x.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have hComp := (trialWindowKernel_measurable (patch_measurable ℓ) 0).comp hArgs
    simpa only [Function.comp_def] using hComp
  rw [funext (fun x : (Space3 × Space3) × Space3 =>
    trialWindowKernel_translate (patch ℓ) x.1.1 x.1.2 x.2)]
  exact hPhase.mul hFixed

private theorem orbitPairWave_measurable {j : ℕ} (t : Index j) (ℓ : ℝ)
    {z : Amp} (hz : Amplitude z) (a : Component) :
    AEStronglyMeasurable (fun x : Space3 × Space3 => orbitPairWave t ℓ x.1 z x.2 a) volume := by
  let ν : Measure (Space3 × Space3) := volume
  let K (x : (Space3 × Space3) × Space3) := trialWindowKernel (patch ℓ) x.1.1 x.1.2 x.2
  let χ := responseCalibrationChi (radius t)
  have hχ : Measurable (fun x : (Space3 × Space3) × Space3 => (χ x.2 : ℂ)) :=
    Complex.measurable_ofReal.comp ((responseCalibrationChi_measurable (radius t)).comp measurable_snd)
  have hInt (d : Component) : AEStronglyMeasurable (fun x : Space3 × Space3 =>
      ∫ k, K (x,k) * ((χ k : ℂ) * z k d)) ν := by
    have hzM : AEStronglyMeasurable (fun x : (Space3 × Space3) × Space3 => z x.2 d)
        (ν.prod volume) := (hz.1 d).aestronglyMeasurable.comp_snd
    have hK : Measurable K := orbitPairKernel_measurable ℓ
    exact (hK.aestronglyMeasurable.mul (hχ.aestronglyMeasurable.mul hzM)).integral_prod_right'
  have ht : Measurable (fun x : Space3 × Space3 => (pairTaper t x.2 : ℂ)) :=
    Complex.measurable_ofReal.comp ((pairTaper_measurable t).comp measurable_snd)
  simp only [orbitPairWave, trialLocalizedWave]
  exact Finset.aestronglyMeasurable_fun_sum _ (fun d _ =>
    (ht.mul ((measurable_screenCoordinate d a).comp measurable_snd)).aestronglyMeasurable.mul (hInt d))

/-- The localized pair of valid amplitudes is almost everywhere measurable in
the position centre. -/
theorem orbit_inner_pair_measurable {j : ℕ} (t : Index j) (ℓ : ℝ)
    {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) :
    AEStronglyMeasurable (orbitInnerPair t ℓ z w) volume := by
  have hPair : AEStronglyMeasurable (fun x : Space3 × Space3 => ∑ a : Component,
      conj (orbitPairWave t ℓ x.1 z x.2 a) * orbitPairWave t ℓ x.1 w x.2 a)
      ((volume : Measure Space3).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact Finset.aestronglyMeasurable_fun_sum _ (fun a _ =>
      (orbitPairWave_measurable t ℓ hz a).star.mul (orbitPairWave_measurable t ℓ hw a))
  exact Complex.continuous_re.comp_aestronglyMeasurable hPair.integral_prod_right'

end QG.Scalar.Dynamics.Einstein
