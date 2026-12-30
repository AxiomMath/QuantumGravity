import QG.Scalar.BlackHoles.Records.OpticalTransport.CarriedFlightPulses
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Variation of the normalized scheduled envelope at its own length. -/

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven

open private contactBump from QG.Scalar.BlackHoles.Records.Outgoing.ExactBodyBank

private theorem contactBump_scale {a b : ℝ} (hab : a < b) (q : ℝ) :
    contactBump hab q = contactBump (by norm_num : (0 : ℝ) < 1) ((q - a) / (b - a)) := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  dsimp only [contactBump]
  have h := (sub_pos.mpr hab).ne'
  simp only [smul_eq_mul]
  congr 1
  · field_simp
  · field_simp
    ring

private theorem integral_scale_translate (f : ℝ → ℝ) (a ℓ : ℝ) (hℓ : 0 < ℓ) :
    (∫ q, f ((q - a) / ℓ)) = ℓ * ∫ q, f q := by
  rw [integral_sub_right_eq_self (fun s => f (s / ℓ)) a, Measure.integral_comp_div,
    abs_of_pos hℓ, smul_eq_mul]

/-- The explicit schedule envelope is the same unit-interval shape at
each contact, with its mass normalization rescaled by the contact length. -/
theorem contactEnvelope_scale {a b : ℝ} (hab : a < b) (q : ℝ) :
    contactEnvelope hab q =
      contactEnvelope (by norm_num : (0 : ℝ) < 1) ((q - a) / (b - a)) / (b - a) := by
  let h : (0 : ℝ) < 1 := by norm_num
  have hm : (∫ q, contactBump hab q) = (b - a) * ∫ q, contactBump h q := by
    simp_rw [contactBump_scale hab]
    exact integral_scale_translate (contactBump h) a (b - a) (sub_pos.mpr hab)
  rw [contactEnvelope, contactEnvelope, ContDiffBump.normed_def, ContDiffBump.normed_def, hm, contactBump_scale hab]
  rw [div_div, mul_comm (b - a)]

/-- Exact whole-line derivative cost of the scheduled envelope. The fixed
unit-interval cost is finite, and the only scale factor is inverse length. -/
theorem contactEnvelope_deriv_integral_scale {a b : ℝ} (hab : a < b) :
    Integrable (fun q => ‖deriv (contactEnvelope hab) q‖) ∧
    (∫ q, ‖deriv (contactEnvelope hab) q‖) =
      (∫ q, ‖deriv (contactEnvelope (by norm_num : (0 : ℝ) < 1)) q‖) / (b - a) := by
  let h : (0 : ℝ) < 1 := by norm_num
  let φ := contactEnvelope h
  have hφ := (contactEnvelope_smoothDensity h).1 1
  have hℓ : 0 < b - a := sub_pos.mpr hab
  have hd (q : ℝ) : deriv (contactEnvelope hab) q = deriv φ ((q - a) / (b - a)) / (b - a) ^ 2 := by
    have hq := ((hasDerivAt_id q).sub_const a).div_const (b - a)
    have he := (((hφ.differentiable (by decide)) ((q - a) / (b - a))).hasDerivAt.comp q hq).div_const (b - a)
    dsimp only [Function.comp_apply, id_eq] at he
    rw [← funext (contactEnvelope_scale hab)] at he
    rw [he.deriv]
    simp only [φ, div_eq_mul_inv, one_mul, pow_two, mul_inv_rev, mul_assoc]
  refine ⟨?_, ?_⟩
  · exact ((contactEnvelope_smoothDensity hab).1 1).continuous_deriv_one.norm.integrable_of_hasCompactSupport
      ((contactBump hab).hasCompactSupport_normed.deriv.norm)
  · simp_rw [hd, norm_div, Real.norm_of_nonneg (sq_nonneg (b - a))]
    rw [integral_div, integral_scale_translate (fun q => ‖deriv φ q‖) a (b - a) hℓ]
    field_simp
    rfl

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- Outside the open calendar window, including at either endpoint,
the actual scheduled pulse is locally zero. -/
theorem flightWindowPulse_hasDerivAt_zero (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated) {q : ℝ} (hq : q ∉ Ioo a b) :
    HasDerivAt (flightWindowPulse pose hab U).op 0 q := by
  apply HasDerivAt.of_notMem_tsupport
  intro h
  apply hq ((contactEnvelope_smoothDensity hab).2.2.2 (closure_mono ?_ h))
  intro s hs
  apply Function.mem_support.mpr
  intro hz
  exact (Function.mem_support.mp hs) (by simp [Pulse.op, flightWindowPulse, hz])

/-- Integrate the actual operator on the whole line. The inverse length
is the cost of switching, and the normalized envelope pays the speed. -/
theorem flightWindowPulse_deriv_integral_bound (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated) {speed : ℝ}
    (hbound : ∀ q ∈ Ioo a b,
      ‖deriv (flightWindowPulse pose hab U).op q‖ ≤ Real.pi * ‖deriv (contactEnvelope hab) q‖ +
        2 * Real.pi * contactEnvelope hab q * speed) :
    let pulse := flightWindowPulse pose hab U
    Integrable (fun q => ‖deriv pulse.op q‖) ∧
    (∫ q, ‖deriv pulse.op q‖) ≤ Real.pi *
      ((∫ q, ‖deriv (contactEnvelope (by norm_num : (0 : ℝ) < 1)) q‖) / (b - a)) + 2 * Real.pi * speed := by
  let φ := contactEnvelope hab
  let pulse := flightWindowPulse pose hab U
  let f := fun q => ‖deriv pulse.op q‖
  let g := fun q => Real.pi * ‖deriv φ q‖ + (2 * Real.pi * speed) * φ q
  have hiφ : Integrable φ := (contactBump hab).integrable_normed
  have hs := contactEnvelope_deriv_integral_scale hab
  have h₁ : Integrable (fun q => Real.pi * ‖deriv φ q‖) := hs.1.const_mul _
  have h₂ : Integrable (fun q => (2 * Real.pi * speed) * φ q) := hiφ.const_mul _
  have hg : Integrable g := h₁.add h₂
  have hφ := (contactEnvelope_smoothDensity hab).2
  have hle (q : ℝ) : f q ≤ g q := by
    by_cases hq : q ∈ Ioo a b
    · calc
        f q ≤ _ := hbound q hq
        _ = g q := by dsimp only [g]; ring
    · have hq' : q ∉ tsupport φ := fun h => hq (hφ.2.2 h)
      have hz := (flightWindowPulse_hasDerivAt_zero pose hab U hq).deriv
      simp only [f, pulse, hz, norm_zero, g, deriv_of_notMem_tsupport hq',
        image_eq_zero_of_notMem_tsupport hq', mul_zero, add_zero, le_refl]
  have hf : Integrable f := hg.mono' (stronglyMeasurable_deriv pulse.op).norm.aestronglyMeasurable
    (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle q)
  refine ⟨hf, (integral_mono hf hg hle).trans_eq ?_⟩
  calc
    (∫ q, g q) = (∫ q, Real.pi * ‖deriv φ q‖) + ∫ q, (2 * Real.pi * speed) * φ q :=
      integral_add h₁ h₂
    _ = _ := by rw [integral_const_mul, integral_const_mul, hs.2, hφ.2.1, mul_one]

end QG.Scalar.Records
