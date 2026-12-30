import QG.Scalar.Laboratory.Communication.Controllers.FrameFourier
import Mathlib.MeasureTheory.Function.Holder

/-! Physical position translations on the forty-leg laboratory frame. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private QG.Scalar.Laboratory.FrameEuclidean QG.Scalar.Laboratory.frameCoordinates QG.Scalar.Laboratory.frameCoordinates_preserving
  from QG.Scalar.Laboratory.Controls.LabFramePlancherel
open private frameChart frameChart_ae from QG.Scalar.Laboratory.Communication.Controllers.FrameFourier

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} {x : Realized c} {j : ℕ}

private abbrev FrameL2 (x : Realized c) := Lp x.H.E 2 (volume : Measure Forty)

private theorem frameTranslate_preserving (Y : Forty) :
    MeasurePreserving (fun X : Forty => X + Y) volume volume :=
  measurePreserving_add_right volume Y

/-- Pull a position section back by adding the displacement in each label. -/
def frameTranslate (x : Realized c) (Y : Forty) : FrameL2 x →ₗᵢ[ℂ] FrameL2 x :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (frameTranslate_preserving Y)

theorem frameTranslate_ae (Y : Forty) (u : FrameL2 x) :
    ⇑(frameTranslate x Y u) =ᵐ[volume] fun X => u (X + Y) :=
  Lp.coeFn_compMeasurePreserving u (frameTranslate_preserving Y)

private def frameTranslationPhase (c : Constants) (j : ℕ) (Y p : Forty) : ℂ :=
  cis (physicalS j * c.length * ∑ i, ⟪p i, Y i⟫_ℝ)

private theorem frameTranslationPhase_memLp (c : Constants) (j : ℕ) (Y : Forty) :
    MemLp (frameTranslationPhase c j Y) ∞ (volume : Measure Forty) := by
  have h : Continuous (frameTranslationPhase c j Y) := by
    unfold frameTranslationPhase cis
    fun_prop
  refine memLp_top_of_bound h.aestronglyMeasurable 1 (.of_forall fun p => ?_)
  exact (Complex.norm_exp_I_mul_ofReal _).le

private def frameModulate (x : Realized c) (j : ℕ) (Y : Forty) : FrameL2 x →L[ℂ] FrameL2 x :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := x.H.E)).holderL volume ∞ 2 2
    ((frameTranslationPhase_memLp c j Y).toLp (frameTranslationPhase c j Y))

private theorem frameModulate_ae (Y : Forty) (u : FrameL2 x) :
    ⇑(frameModulate x j Y u) =ᵐ[volume] fun p => frameTranslationPhase c j Y p • u p := by
  let h := frameTranslationPhase_memLp c j Y
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ (E := x.H.E)).coeFn_holder (r := 2)
    (h.toLp (frameTranslationPhase c j Y)) u, h.coeFn_toLp] with p hp hPhase
  change frameModulate x j Y u p = _ at hp
  rw [hp]
  exact congrArg (· • u p) hPhase

private theorem positionRow_add (X Y p : Forty) :
    positionRow c (physicalS j) p (X + Y) =
      positionRow c (physicalS j) p X * frameTranslationPhase c j Y p := by
  simp only [positionRow, frameTranslationPhase, Pi.add_apply, inner_add_right,
    Finset.sum_add_distrib, mul_add, cis, Complex.ofReal_add, Complex.exp_add, mul_assoc]

private theorem frameFourier_symm_modulate_toLp (Y : Forty) {g : Forty → x.H.E}
    (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume) :
    (frameFourier x j).symm (frameModulate x j Y (hg₂.toLp g)) =
      frameTranslate x Y ((frameFourier x j).symm (hg₂.toLp g)) := by
  let g' := fun p => frameTranslationPhase c j Y p • g p
  have hg'₁ : Integrable g' := hg₁.smul_of_top_right (frameTranslationPhase_memLp c j Y)
  have hg'₂ : MemLp g' 2 volume := (frameTranslationPhase_memLp c j Y).smul hg₂
  have hM : frameModulate x j Y (hg₂.toLp g) = hg'₂.toLp g' := by
    apply Lp.ext
    filter_upwards [frameModulate_ae (j := j) Y (hg₂.toLp g), hg₂.coeFn_toLp,
      hg'₂.coeFn_toLp] with p hp h₂ h'
    rw [hp, h₂, h']
  rw [hM]
  let u := (frameFourier x j).symm (hg₂.toLp g)
  apply Lp.ext
  filter_upwards [frameFourier_symm_toLp_ae (j := j) hg'₁ hg'₂, frameTranslate_ae Y u,
    (frameTranslate_preserving Y).quasiMeasurePreserving.ae
      (frameFourier_symm_toLp_ae (j := j) hg₁ hg₂)] with X h₁ h₂ h₃
  rw [h₁, h₂]
  change u (X + Y) = _ at h₃
  rw [h₃]
  apply integral_congr_ae
  filter_upwards with p
  rw [positionRow_add, mul_smul]

private theorem frameFourier_symm_modulate (Y : Forty) (u : FrameL2 x) :
    (frameFourier x j).symm (frameModulate x j Y u) =
      frameTranslate x Y ((frameFourier x j).symm u) := by
  let A := frameChart x.H.E
  let S := SchwartzMap.toLpCLM ℂ (E := QG.Scalar.Laboratory.FrameEuclidean) x.H.E 2 volume
  have hS : DenseRange S := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hD : DenseRange (A.symm ∘ S) := A.symm.surjective.denseRange.comp hS A.symm.continuous
  apply DenseRange.induction_on (p := fun v : FrameL2 x =>
    (frameFourier x j).symm (frameModulate x j Y v) =
      frameTranslate x Y ((frameFourier x j).symm v)) hD u
  · exact isClosed_eq ((frameFourier x j).symm.continuous.comp (frameModulate x j Y).continuous)
      ((frameTranslate x Y).continuous.comp (frameFourier x j).symm.continuous)
  intro f
  let g := f ∘ QG.Scalar.Laboratory.frameCoordinates.symm
  have hP := QG.Scalar.Laboratory.frameCoordinates_preserving.symm QG.Scalar.Laboratory.frameCoordinates
  have hg₁ : Integrable g := hP.integrable_comp_of_integrable f.integrable
  have hg₂ : MemLp g 2 volume := (f.memLp 2 volume).comp_measurePreserving hP
  have hG : A.symm (S f) = hg₂.toLp g := by
    apply A.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [f.coeFn_toLp 2 volume, frameChart_ae _ (hg₂.toLp g),
      QG.Scalar.Laboratory.frameCoordinates_preserving.quasiMeasurePreserving.ae_eq_comp hg₂.coeFn_toLp]
      with p hf hChart hg
    rw [hChart, hg]
    simpa only [S, SchwartzMap.toLpCLM_apply, g, Function.comp_apply,
      MeasurableEquiv.symm_apply_apply] using hf
  change (frameFourier x j).symm (frameModulate x j Y (A.symm (S f))) =
    frameTranslate x Y ((frameFourier x j).symm (A.symm (S f)))
  rw [hG]
  exact frameFourier_symm_modulate_toLp Y hg₁ hg₂

/-- The translation `X ↦ X + Y` has the positive character in momentum,
with the same physical scale as the original position row. -/
theorem frameFourier_translate (Y : Forty) (u : FrameL2 x) :
    ⇑(frameFourier x j (frameTranslate x Y u)) =ᵐ[volume]
      fun p => cis (physicalS j * c.length * ∑ i, ⟪p i, Y i⟫_ℝ) • frameFourier x j u p := by
  have h := frameFourier_symm_modulate (j := j) Y (frameFourier x j u)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  rw [← h, LinearIsometryEquiv.apply_symm_apply]
  exact frameModulate_ae Y (frameFourier x j u)

end QG.Scalar.Measurements.Laboratory
