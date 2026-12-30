import QG.Scalar.Fields.SplitStress.LabSplitFourier
import QG.Scalar.Fields.SplitStress.LabSplitSchur

/-! Theorem 6 · The actual weighted mixed one-body kernel with a bounded measurable
multiplier. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab
open Boson.Labels (transformSchwartz transformSchwartz_apply)

set_option autoImplicit false

private def mixedLegConstant (c : Constants) : ℝ := (labSplitY_norm_le c).choose

private theorem mixedLegConstant_nonneg (c : Constants) : 0 ≤ mixedLegConstant c :=
  (labSplitY_norm_le c).choose_spec.1

private theorem mixedLeg_le (c : Constants) (h : Mat3) (hh : h.PosDef)
    (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) (j : Index) (k : Space3) (i : Component) :
    ‖labSplitY c h j k i‖ ≤ mixedLegConstant c * Real.sqrt ‖k‖ :=
  (labSplitY_norm_le c).choose_spec.2 h hh hclose j k i

private def mixedEnvelope (c : Constants) (R : Smoothing) : SchwartzMap Space3 ℂ :=
  mixedLegConstant c ^ 2 • transformSchwartz R.u

/-- A uniform constant for the weighted mixed operator, using the Fourier
transform of the prescribed spatial profile. -/
def labSplitMixedConstant (c : Constants) (R : Smoothing) : ℝ :=
  labSplitSchurConstant (mixedEnvelope c R)

theorem labSplitMixedConstant_nonneg (c : Constants) (R : Smoothing) :
    0 ≤ labSplitMixedConstant c R :=
  labSplitSchurConstant_nonneg _

variable (c : Constants) (R : Smoothing) (h : Mat3) (j j' : Index) (i i' : Component)
variable (ρ : ℝ) (P : Space3 → Space3 → ℂ)

/-- With the incoming energy weight, the mixed pair contributes the
outgoing coefficient times the conjugate incoming coefficient. -/
def labSplitMixedKernel (k l : Space3) : ℂ :=
  (labSplitY c h j k i * conj (labSplitY c h j' l i') / ((1 + ‖l‖ : ℝ) : ℂ)) *
    transform R.u (ρ • (k - l)) * P k l

variable (hP : Measurable (fun p : Space3 × Space3 => P p.1 p.2))

include hP in
theorem labSplitMixedKernel_measurable :
    Measurable (fun p : Space3 × Space3 => labSplitMixedKernel c R h j j' i i' ρ P p.1 p.2) := by
  have hOut : Measurable (fun p : Space3 × Space3 => labSplitY c h j p.1 i) :=
    (labSplitY_measurable c h j i).comp measurable_fst
  have hIn : Measurable (fun p : Space3 × Space3 => conj (labSplitY c h j' p.2 i')) :=
    Complex.continuous_conj.measurable.comp ((labSplitY_measurable c h j' i').comp measurable_snd)
  have hD : Measurable (fun p : Space3 × Space3 => ((1 + ‖p.2‖ : ℝ) : ℂ)) := by fun_prop
  have hS : Continuous (fun p : Space3 × Space3 => transformSchwartz R.u (ρ • (p.1 - p.2))) :=
    (transformSchwartz R.u).continuous.comp (by fun_prop)
  simpa only [labSplitMixedKernel, transformSchwartz_apply, Pi.mul_def, Pi.div_def] using
    (((hOut.mul hIn).div hD).mul hS.measurable).mul hP

variable (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16)
variable (hP_le : ∀ k l, ‖P k l‖ ≤ 1)

include hh hclose hP_le in
private theorem mixedKernel_le (k l : Space3) :
    ‖labSplitMixedKernel c R h j j' i i' ρ P k l‖ ≤
      labSplitSchurWeight k l * ‖mixedEnvelope c R (ρ • (k - l))‖ := by
  have hB := mixedLegConstant_nonneg c
  have hD : 0 ≤ 1 + ‖l‖ := by positivity
  simp only [labSplitMixedKernel, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg hD]
  calc
    _ ≤ ‖labSplitY c h j k i‖ * ‖labSplitY c h j' l i'‖ / (1 + ‖l‖) *
        ‖transform R.u (ρ • (k - l))‖ :=
      mul_le_of_le_one_right (by positivity) (hP_le k l)
    _ ≤ ((mixedLegConstant c * Real.sqrt ‖k‖) * (mixedLegConstant c * Real.sqrt ‖l‖)) /
        (1 + ‖l‖) * ‖transform R.u (ρ • (k - l))‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul (mixedLeg_le c h hh hclose j k i) (mixedLeg_le c h hh hclose j' l i')
            (norm_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _))) hD) (norm_nonneg _)
    _ = _ := by
      rw [labSplitSchurWeight, mixedEnvelope, smul_apply, norm_smul,
        Real.norm_of_nonneg (sq_nonneg _), transformSchwartz_apply, Real.sqrt_mul (norm_nonneg k)]
      ring

include hh hclose hP hP_le in
/-- The mixed one-body integral operator on complex L² of Lebesgue volume. -/
def labSplitMixedOperator (hρ : 0 < ρ) :
    Lp ℂ 2 (volume : Measure Space3) →L[ℂ] Lp ℂ 2 (volume : Measure Space3) :=
  labSplitSchurOperator (labSplitMixedKernel_measurable c R h j j' i i' ρ P hP)
    (mixedKernel_le c R h j j' i i' ρ P hh hclose hP_le) hρ

include hh hclose hP hP_le in
/-- The product defining the applied integral is integrable for every outgoing
momentum and every L² input. -/
theorem labSplitMixed_integrable_apply (hρ : 0 < ρ) (f : Lp ℂ 2 (volume : Measure Space3))
    (k : Space3) : Integrable (fun l => labSplitMixedKernel c R h j j' i i' ρ P k l * f l) :=
  labSplitSchur_integrable_apply (labSplitMixedKernel_measurable c R h j j' i i' ρ P hP)
    (mixedKernel_le c R h j j' i i' ρ P hh hclose hP_le) hρ (Lp.memLp f) k

include hh hclose hP hP_le in
/-- The operator acts almost everywhere by the literal weighted kernel integral. -/
theorem labSplitMixedOperator_ae_eq (hρ : 0 < ρ) (f : Lp ℂ 2 (volume : Measure Space3)) :
    labSplitMixedOperator c R h j j' i i' ρ P hP hh hclose hP_le hρ f =ᵐ[volume]
      fun k => ∫ l, labSplitMixedKernel c R h j j' i i' ρ P k l * f l :=
  labSplitSchurOperator_ae_eq (labSplitMixedKernel_measurable c R h j j' i i' ρ P hP)
    (mixedKernel_le c R h j j' i i' ρ P hh hclose hP_le) hρ f

include hh hclose hP hP_le in
/-- The same constant controls every positive width, with an extra factor
at widths smaller than one. -/
theorem labSplitMixedOperator_norm_le (hρ : 0 < ρ) :
    ‖labSplitMixedOperator c R h j j' i i' ρ P hP hh hclose hP_le hρ‖ ≤
      labSplitMixedConstant c R * max 1 ρ⁻¹ / ρ ^ 3 := by
  simpa only [labSplitMixedOperator, labSplitMixedConstant, labSplitSchurBound, mul_comm] using
    labSplitSchurOperator_norm_le (labSplitMixedKernel_measurable c R h j j' i i' ρ P hP)
      (mixedKernel_le c R h j j' i i' ρ P hh hclose hP_le) hρ

include hh hclose hP hP_le in
/-- At widths at least two the estimate is uniform in the metric, indices and multiplier. -/
theorem labSplitMixedOperator_norm_le_large (hρ : 2 ≤ ρ) :
    ‖labSplitMixedOperator c R h j j' i i' ρ P hP hh hclose hP_le (by linarith : 0 < ρ)‖ ≤
      labSplitMixedConstant c R / ρ ^ 3 :=
  labSplitSchurOperator_norm_le_large (labSplitMixedKernel_measurable c R h j j' i i' ρ P hP)
    (mixedKernel_le c R h j j' i i' ρ P hh hclose hP_le) hρ

end QG.Scalar.Fields
