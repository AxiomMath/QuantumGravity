import QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestRadialWindows
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestVelocityProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The radial tensor inclusion in the extended rest-fibre measure. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass

open private velocityMeasure_isometry velocityMeasure_neg
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry
open private normalized_smooth from QG.Scalar.Scattering.AnnularFrames.CellAnnularProfile
open private restRadialBounds from QG.Scalar.Scattering.AnnularFrames.CellAnnularRestRadialWindows

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable (μ : Measure X)

private instance : SFinite velocityMeasure := by
  unfold velocityMeasure
  infer_instance

private theorem eLpNorm_radialWindow (inside : Bool) :
    eLpNorm (restRadialWindow inside) 2 velocityMeasure = 1 := by
  rw [(restRadialWindow_memLp inside).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  have h : (fun u => ‖restRadialWindow inside u‖ ^ (2 : ℝ≥0∞).toReal) =
      fun u => restRadialWindow inside u ^ (2 : ℕ) := by
    funext u
    norm_num [Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  rw [h, restRadialWindow_integral, Real.one_rpow, ENNReal.ofReal_one]

private def radialTensor (inside : Bool) (f : Lp E 2 μ) (z : Space3 × X) : E :=
  (restRadialWindow inside z.1 : ℂ) • f z.2

private theorem measurable_radialTensor (inside : Bool) (f : Lp E 2 μ) :
    Measurable (radialTensor μ inside f) := by
  have h : Continuous (restRadialWindow inside) :=
    (normalized_smooth (restRadialBounds inside).1 (restRadialBounds inside).2 0).continuous
  exact ((Complex.continuous_ofReal.comp h).measurable.comp measurable_fst).smul
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)

variable [SFinite μ]

private theorem eLpNorm_radialTensor (inside : Bool) (f : Lp E 2 μ) :
    eLpNorm (radialTensor μ inside f) 2 (velocityMeasure.prod μ) = eLpNorm f 2 μ := by
  have hu : Continuous (restRadialWindow inside) :=
    (normalized_smooth (restRadialBounds inside).1 (restRadialBounds inside).2 0).continuous
  have hf := (Lp.stronglyMeasurable f).measurable
  have hpow : 0 ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_nonneg
  have he (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
  calc
    _ = eLpNorm (restRadialWindow inside) 2 velocityMeasure * eLpNorm f 2 μ := by
      simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by simp : (2 : ℝ≥0∞) ≠ ∞) (measurable_radialTensor μ inside f).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by simp : (2 : ℝ≥0∞) ≠ ∞) hu.measurable.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by simp : (2 : ℝ≥0∞) ≠ ∞) hf.aestronglyMeasurable,
        radialTensor, enorm_smul, he, ENNReal.mul_rpow_of_nonneg _ _ hpow]
      rw [lintegral_prod_mul (hu.measurable.enorm.pow_const _).aemeasurable
        (hf.enorm.pow_const _).aemeasurable, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ = _ := by rw [eLpNorm_radialWindow, one_mul]

private theorem memLp_radialTensor (inside : Bool) (f : Lp E 2 μ) :
    MemLp (radialTensor μ inside f) 2 (velocityMeasure.prod μ) := by
  rw [memLp_iff, eLpNorm_radialTensor]
  exact (Lp.memLp f).eLpNorm_lt_top

private def radialTensorLp (inside : Bool) (f : Lp E 2 μ) : Lp E 2 (velocityMeasure.prod μ) :=
  (memLp_radialTensor μ inside f).toLp _

private theorem ae_radialTensorLp (inside : Bool) (f : Lp E 2 μ) :
    ⇑(radialTensorLp μ inside f) =ᵐ[velocityMeasure.prod μ] radialTensor μ inside f :=
  MemLp.coeFn_toLp (memLp_radialTensor μ inside f)

/-- Tensor with a real radial unit profile supported on one side of the
radius-two cut, preserving the full `L²` norm of the rest wave. -/
def restRadialTensorEmbedding (inside : Bool) : Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 (velocityMeasure.prod μ) where
  toFun := radialTensorLp μ inside
  map_add' f g := by
    apply Lp.ext
    filter_upwards [ae_radialTensorLp μ inside (f + g), ae_radialTensorLp μ inside f,
      ae_radialTensorLp μ inside g, (Measure.quasiMeasurePreserving_snd (μ := velocityMeasure)).ae
        (Lp.coeFn_add f g), Lp.coeFn_add (radialTensorLp μ inside f) (radialTensorLp μ inside g)]
      with z hfg hf hg hadd hsum
    rw [hfg, hsum, Pi.add_apply, hf, hg, radialTensor, hadd, Pi.add_apply, smul_add]
    rfl
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [ae_radialTensorLp μ inside (a • f), ae_radialTensorLp μ inside f,
      (Measure.quasiMeasurePreserving_snd (μ := velocityMeasure)).ae (Lp.coeFn_smul a f),
      Lp.coeFn_smul a (radialTensorLp μ inside f)] with z haf hf hs₁ hs₂
    rw [haf, RingHom.id_apply, hs₂, Pi.smul_apply, hf]
    change (restRadialWindow inside z.1 : ℂ) • (a • f) z.2 =
      a • (restRadialWindow inside z.1 : ℂ) • f z.2
    rw [hs₁, Pi.smul_apply, smul_comm]
  norm_map' f := by
    change ‖radialTensorLp μ inside f‖ = ‖f‖
    rw [Lp.norm_def, eLpNorm_congr_ae (ae_radialTensorLp μ inside f), eLpNorm_radialTensor]
    rfl

theorem ae_restRadialTensorEmbedding (inside : Bool) (f : Lp E 2 μ) :
    ⇑(restRadialTensorEmbedding μ inside f) =ᵐ[velocityMeasure.prod μ]
      fun z => (restRadialWindow inside z.1 : ℂ) • f z.2 :=
  ae_radialTensorLp μ inside f

theorem restRadialTensorEmbedding_support (inside : Bool) (f : Lp E 2 μ) :
    ∀ᵐ z ∂velocityMeasure.prod μ,
      ((restRadialTensorEmbedding μ inside f) z ≠ 0) → (‖z.1‖ < 2 ↔ inside = true) := by
  filter_upwards [ae_restRadialTensorEmbedding μ inside f] with z hz hn
  refine restRadialWindow_support inside ?_
  intro hr
  exact hn (by simp [hz, hr])

/-- Pulling back both coordinates by a rest rotation commutes with
the radial inclusion. The rest-wave coordinate uses its own physical measure. -/
theorem restRadialTensorEmbedding_rotate (inside : Bool) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {T : X → X} (hT : MeasurePreserving T μ μ) (f : Lp E 2 μ) :
    restRadialTensorEmbedding μ inside (Lp.compMeasurePreserving T hT f) =
      Lp.compMeasurePreserving (Prod.map R T) ((velocityMeasure_isometry R).prod hT)
        (restRadialTensorEmbedding μ inside f) := by
  let hP := (velocityMeasure_isometry R).prod hT
  apply Lp.ext
  filter_upwards [ae_restRadialTensorEmbedding μ inside (Lp.compMeasurePreserving T hT f),
    Lp.coeFn_compMeasurePreserving (restRadialTensorEmbedding μ inside f) hP,
    hP.quasiMeasurePreserving.ae (ae_restRadialTensorEmbedding μ inside f),
    (Measure.quasiMeasurePreserving_snd (μ := velocityMeasure)).ae
      (Lp.coeFn_compMeasurePreserving f hT)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, Function.comp_apply, h₃]
  change (restRadialWindow inside z.1 : ℂ) • (Lp.compMeasurePreserving T hT f) z.2 =
    (restRadialWindow inside (R z.1) : ℂ) • f (T z.2)
  rw [restRadialWindow_rotation inside]
  exact congrArg ((restRadialWindow inside z.1 : ℂ) • ·) h₄

/-- Negating the extra velocity while reversing the rest wave intertwines
the physical antiunitary action. -/
theorem restRadialTensorEmbedding_reverse (inside : Bool) (C : E ≃ₗᵢ⋆[ℂ] E)
    {T : X → X} (hT : MeasurePreserving T μ μ) (f : Lp E 2 μ) :
    restRadialTensorEmbedding μ inside
      (C.toContinuousLinearEquiv.toContinuousLinearMap.compLp (Lp.compMeasurePreserving T hT f)) =
    C.toContinuousLinearEquiv.toContinuousLinearMap.compLp
      (Lp.compMeasurePreserving (Prod.map Neg.neg T) (velocityMeasure_neg.prod hT)
        (restRadialTensorEmbedding μ inside f)) := by
  let K := C.toContinuousLinearEquiv.toContinuousLinearMap
  let g := Lp.compMeasurePreserving T hT f
  let hP := velocityMeasure_neg.prod hT
  let w := restRadialTensorEmbedding μ inside f
  apply Lp.ext
  filter_upwards [ae_restRadialTensorEmbedding μ inside (K.compLp g),
    K.coeFn_compLp' (Lp.compMeasurePreserving (Prod.map Neg.neg T) hP w),
    Lp.coeFn_compMeasurePreserving w hP,
    hP.quasiMeasurePreserving.ae (ae_restRadialTensorEmbedding μ inside f),
    (Measure.quasiMeasurePreserving_snd (μ := velocityMeasure)).ae (K.coeFn_compLp' g),
    (Measure.quasiMeasurePreserving_snd (μ := velocityMeasure)).ae
      (Lp.coeFn_compMeasurePreserving f hT)] with z h₁ h₂ h₃ h₄ h₅ h₆
  change w (Prod.map Neg.neg T z) = _ at h₄
  rw [h₁, h₂, h₃, Function.comp_apply, h₄]
  change (restRadialWindow inside z.1 : ℂ) • (K.compLp g) z.2 =
    C ((restRadialWindow inside (-z.1) : ℂ) • f (T z.2))
  rw [show (K.compLp g) z.2 = K (g z.2) from h₅, show g z.2 = f (T z.2) from h₆,
    restRadialWindow_reversal, map_smulₛₗ, Complex.conj_ofReal]
  rfl

/-- The radial factor is invariant under the actual rotationless-rest
Lorentz cocycle of the packet and external velocity. -/
theorem restRadialWindow_lorentz (inside : Bool) (A : Lorentz) (v u : Space3) :
    restRadialWindow inside (velocityToRest (velocityAction A v) (velocityAction A u)) =
      restRadialWindow inside (velocityToRest v u) :=
  restRadialWindow_radial inside (velocityToRest_action_norm A v u)

theorem restRadialWindow_velocityReverse (inside : Bool) (v u : Space3) :
    restRadialWindow inside (velocityToRest (-v) (-u)) = restRadialWindow inside (velocityToRest v u) := by
  rw [velocityToRest_reverse, restRadialWindow_reversal]

end QG.Scalar.Scattering.AnnularFrame
