import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreMotion

/-! The physical centre-translation character and the unchanged dyad support. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open QG.Scalar.Microscopic.ClockFibreL2 (hilbertProductFubini hilbertProductFubini_ae)
open QG.Scalar.Microscopic.ReleasedClockResolution (CentreL2 centreMomentum productCentreMomentum productCentreMomentum_sections)
open private translationCharacter centreMomentum_motion
  from QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreMotion
open private momentumScale from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

set_option autoImplicit false

local instance centreTranslationMeasurableSpace : MeasurableSpace completedHilbert.E := borel _
local instance centreTranslationBorelSpace : BorelSpace completedHilbert.E := ⟨rfl⟩

local notation "vol" => (volume : Measure Space3)

private theorem translationCharacter_scaled (Y p : Space3) :
    translationCharacter (LinearIsometryEquiv.refl ℝ Space3) Y (momentumScale • p) =
      cis (-⟪Y, p⟫_ℝ) := by
  have hScale : (2 * Real.pi) * momentumScale = 1 := by
    unfold momentumScale
    exact mul_inv_cancel₀ (by positivity)
  have hInner : 2 * Real.pi * ⟪-Y, momentumScale • p⟫_ℝ = -⟪Y, p⟫_ℝ := by
    rw [real_inner_smul_right, inner_neg_left, ← mul_assoc, hScale, one_mul]
  change (Real.fourierChar ⟪-Y, momentumScale • p⟫_ℝ : ℂ) = cis (-⟪Y, p⟫_ℝ)
  rw [Real.fourierChar_apply, hInner, cis, mul_comm Complex.I]

variable (μ : Measure Front.Fine)

local notation "spatial" => (μ.prod (volume : Measure Space3))
local notation "V" => Lp completedHilbert.E 2 spatial

/-- Translating the centre by pullback through subtraction multiplies the
centre Fourier transform by the physical character. -/
theorem productCentreMomentum_translation (Y : Space3) {v w : V}
    (hw : ∀ᵐ q ∂spatial, w q = v (q.1, q.2 - Y)) :
    ∀ᵐ q ∂spatial, productCentreMomentum w q =
      cis (-⟪Y, q.2⟫_ℝ) • productCentreMomentum v q := by
  let M := productCentreMomentum (H := completedHilbert) v
  let N := productCentreMomentum (H := completedHilbert) w
  have hPhase : Measurable (fun q : Front.Fine × Space3 => cis (-⟪Y, q.2⟫_ℝ)) := by
    have h : Continuous (fun p : Space3 => cis (-⟪Y, p⟫_ℝ)) := by
      unfold cis
      fun_prop
    exact h.measurable.comp measurable_snd
  change ∀ᵐ q ∂spatial, N q = cis (-⟪Y, q.2⟫_ℝ) • M q
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable N).measurable
    (hPhase.smul (Lp.stronglyMeasurable M).measurable))).mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hw, hilbertProductFubini_ae v,
    hilbertProductFubini_ae w, productCentreMomentum_sections v, productCentreMomentum_sections w]
    with q hPos hvq hwq hM hN
  have hFibre : hilbertProductFubini w q =ᵐ[vol] fun x => hilbertProductFubini v q (x - Y) := by
    filter_upwards [hwq, hPos, (measurePreserving_sub_right vol Y).quasiMeasurePreserving.ae_eq_comp hvq]
      with p h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  have hMove := centreMomentum_motion (LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (LinearIsometryEquiv.refl ℝ Space3) Y (hilbertProductFubini v q) (hilbertProductFubini w q) hFibre
  filter_upwards [hN, hMove, hM] with p h₁ h₂ h₃
  change centreMomentum (hilbertProductFubini w q) p =
    translationCharacter (LinearIsometryEquiv.refl ℝ Space3) Y (momentumScale • p) •
      centreMomentum (hilbertProductFubini v q) p at h₂
  rw [translationCharacter_scaled] at h₂
  exact h₁.trans (h₂.trans (congrArg (cis (-⟪Y, p⟫_ℝ) • ·) h₃.symm))

/-- Centre Fourier analysis leaves the fine-label dyad unchanged. -/
theorem productCentreMomentum_dyad_support (j : ℕ) {v : V}
    (hv : ∀ᵐ q ∂spatial, v q ≠ 0 → q.1.1.1 = j) :
    ∀ᵐ q ∂spatial, productCentreMomentum v q ≠ 0 → q.1.1.1 = j := by
  let M := productCentreMomentum (H := completedHilbert) v
  have hdyad : MeasurableSet {q : Front.Fine × Space3 | q.1.1.1 = j} :=
    measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp measurable_fst)) measurable_const
  have hnonzero : MeasurableSet {q : Front.Fine × Space3 | M q ≠ 0} :=
    (measurableSet_eq_fun (Lp.stronglyMeasurable M).measurable measurable_const).compl
  change ∀ᵐ q ∂spatial, M q ≠ 0 → q.1.1.1 = j
  refine (Measure.ae_prod_iff_ae_ae (hnonzero.imp hdyad)).mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hv, hilbertProductFubini_ae v,
    productCentreMomentum_sections v] with q hq hvq hM
  by_cases hj : q.1.1 = j
  · exact ae_of_all _ fun _ _ => hj
  · have hz : hilbertProductFubini v q = 0 := by
      apply Lp.ext
      filter_upwards [hq, hvq, Lp.coeFn_zero completedHilbert.E 2 vol] with p h₁ h₂ h₃
      rw [h₂, h₃]
      exact not_ne_iff.mp (fun hn => hj (h₁ hn))
    rw [hz, map_zero] at hM
    filter_upwards [hM, Lp.coeFn_zero completedHilbert.E 2 vol] with p hp hp₀ hne
    exact (hne (hp.trans hp₀)).elim

end QG.Scalar.Integration.RegisteredClockBlocks
