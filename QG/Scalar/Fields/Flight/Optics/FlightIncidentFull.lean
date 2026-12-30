import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenInfrared

/-! The weighted low-energy amplitude controls the full inverse half-energy weight. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

theorem flight_incident_full {c : Constants} {f : Amp} (hf : Amplitude f) {D : ℝ} :
    let W := fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖))⁻¹
    let g := {k : Space3 | c.hbar * ‖k‖ ≤ 1}.indicator (weightAmp (fun k => 1 + W k) f)
    Amplitude g → normAmp g ≤ D →
      Amplitude (weightAmp W f) ∧ normAmp (weightAmp W f) ≤ D + normAmp f := by
  intro W g hg hgNorm
  let r (k : Space3) : ℝ := if c.hbar * ‖k‖ ≤ 1 then -1 else W k
  have hEnergy : Measurable (fun k : Space3 => c.hbar * ‖k‖) :=
    measurable_const.mul continuous_norm.measurable
  have hW : Measurable W := (Real.continuous_sqrt.measurable.comp hEnergy).inv
  have hr : Measurable r := Measurable.ite
    (measurableSet_le hEnergy measurable_const) measurable_const hW
  have hrBound : ∀ᵐ k ∂volume, |r k| ≤ 1 := by
    refine ae_of_all _ fun k => ?_
    by_cases hk : c.hbar * ‖k‖ ≤ 1
    · simp [r, hk]
    · change |(if c.hbar * ‖k‖ ≤ 1 then (-1 : ℝ) else W k)| ≤ 1
      rw [ite_eq_right hk, abs_of_nonneg (by dsimp [W]; positivity)]
      apply inv_le_one_of_one_le₀
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_of_not_ge hk)
  obtain ⟨hrAmp, hrNorm⟩ := QG.Scalar.Laboratory.faceGreen_bounded_weight hr zero_le_one hrBound hf
  have hSplit : weightAmp W f = g + weightAmp r f := by
    funext k i
    by_cases hk : c.hbar * ‖k‖ ≤ 1
    · have hMem : k ∈ {k : Space3 | c.hbar * ‖k‖ ≤ 1} := hk
      simp only [g, indicator_of_mem hMem, weightAmp, r, ite_eq_left hk, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg]
      ring
    · have hMem : k ∉ {k : Space3 | c.hbar * ‖k‖ ≤ 1} := hk
      simp [g, hMem, r, hk, weightAmp]
  rw [hSplit]
  exact ⟨amplitude_add hg hrAmp, (QG.Scalar.Laboratory.faceGreen_amplitude_triangle hg hrAmp).trans
    (add_le_add hgNorm (by simpa only [one_mul] using hrNorm))⟩

end QG.Scalar.Fields
