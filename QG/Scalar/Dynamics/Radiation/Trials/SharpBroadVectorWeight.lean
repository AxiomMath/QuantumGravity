import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Boson.AmpSpace

/-! Cancellation of the two energy weights on an exact Hamiltonian velocity. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

theorem broad_vector_weight {c : Constants} {y z : Amp} (hy : Amplitude y) (hz : Amplitude z)
    (he : toEnergy c y =ᵐ[volume] vectorField z) :
    Amplitude (toAmp c y) ∧ normAmp (toAmp c y) = c.hbar⁻¹ * normAmp z := by
  let a : ℂ := -Complex.I * (c.hbar⁻¹ : ℝ)
  have hEq : toAmp c y =ᵐ[volume] a • z := by
    filter_upwards [he, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hk₀
    let q : ℝ := Real.sqrt (c.hbar * ‖k‖)
    have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk₀
    have hq : 0 < q := Real.sqrt_pos.mpr (mul_pos c.quantum hkn)
    have hqSq : (q : ℂ)^2 = (c.hbar : ℂ) * (‖k‖ : ℂ) := by
      exact_mod_cast Real.sq_sqrt (mul_nonneg c.quantum.le hkn.le)
    have hCancel : (q : ℂ)⁻¹ * (q : ℂ)⁻¹ * (‖k‖ : ℂ) = (c.hbar : ℂ)⁻¹ := by
      rw [← pow_two, inv_pow, hqSq, mul_inv_rev]
      calc
        _ = (c.hbar : ℂ)⁻¹ * ((‖k‖ : ℂ)⁻¹ * (‖k‖ : ℂ)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hkn.ne'), mul_one]
    change q • y k = vectorField z k at hk
    have hyk : y k = q⁻¹ • vectorField z k := by
      rw [← hk, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
    funext i
    change (q⁻¹ : ℝ) • y k i = a * z k i
    rw [hyk]
    simp only [Pi.smul_apply, vectorField, Complex.real_smul, a, Complex.ofReal_inv]
    calc
      _ = -Complex.I * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹ * ‖k‖) * z k i := by ring
      _ = _ := by rw [hCancel]
  have ha : Amplitude (a • z) := amplitude_smul a hz
  refine ⟨⟨((amplitude_congr hEq).mpr ha).1, ?_⟩, ?_⟩
  · filter_upwards [hy.2] with k hk
    exact screen_smul (((Real.sqrt (c.hbar * ‖k‖))⁻¹ : ℝ) : ℂ) hk
  rw [normAmp_congr hEq, ← ampLp_norm ha, ampLp_smul a hz, norm_smul, ampLp_norm hz]
  simp only [a, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr c.quantum.le)]

end QG.Scalar.Dynamics.Radiation
