import QG.Scalar.Fields.Newton.Readings.HighFlightDerivative
import QG.Scalar.Fields.Newton.Readings.HighFlightDifferential
import QG.Scalar.Dynamics.Einstein.MarkedWords.FreeCutTangent

/-! Return a solution of the conjugated equation to the full laboratory equation. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Dynamics.Radiation
open private freeFlight_real_smul from QG.Scalar.Dynamics.Einstein.MarkedWords.FreeCutTangent
open private response_weight_flight from QG.Scalar.Dynamics.Einstein.Response.ResponseCurveFree
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Undoing the interaction-frame rotation restores the full velocity in
physical Lebesgue L² and in the order-one weighted label space. -/
theorem high_flight_lift (c : Constants) {s rate : ℝ} {p : ℝ → ℝ} {z : ℝ → Amp}
    {R : ValidAmp → Amp} (hp : HasDerivAt p rate s) (hz : ∀ u, Amplitude (z u))
    (hw : ∀ u m, Amplitude (weightAmp (labelWeight m) (z u)))
    (hR : ∀ x, Amplitude (R x) ∧ ∀ m, Amplitude (weightAmp (labelWeight m) (R x))) :
    let a := -1 / c.hbar
    let g := a • highFlightDirection (p s) R ⟨z s, hz s⟩
    let f (u : ℝ) := freeFlight (p u) (z u)
    let d := rate • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (f s)) +
      R ⟨f s, freeFlight_valid _ (hz s)⟩
    HasDerivAt (fun u => ampLp (z u)) (ampLp g) s →
    HasDerivAt (fun u => ampLp (weightAmp (labelWeight 1) (z u)))
      (ampLp (weightAmp (labelWeight 1) g)) s →
    HasDerivAt (fun u => ampLp (f u)) (ampLp (a • d)) s ∧
    HasDerivAt (fun u => ampLp (weightAmp (labelWeight 1) (f u)))
      (ampLp (weightAmp (labelWeight 1) (a • d))) s := by
  intro a g f d hDeriv hDerivW
  let r := R ⟨f s, freeFlight_valid _ (hz s)⟩
  have hr := hR ⟨f s, freeFlight_valid _ (hz s)⟩
  have hgp : g = a • freeFlight (-(p s)) r := rfl
  have hg : Amplitude g := by
    rw [hgp]
    exact line_valid (freeFlight_valid _ hr.1) a
  have hgW : Amplitude (weightAmp (labelWeight 1) g) := by
    rw [hgp, weightAmp_real_smul, response_weight_flight]
    exact line_valid (freeFlight_valid _ (hr.2 1)) a
  have hInverse : freeFlight (p s) g = a • r := by
    rw [hgp, freeFlight_real_smul, ← freeFlight_add_time, neg_add_cancel, freeFlight_zero]
  have hScale : a * c.hbar = -1 :=
    div_mul_cancel₀ (-1) c.quantum.ne'
  have hScaleC : (a : ℂ) * (c.hbar : ℂ) = -1 := by exact_mod_cast hScale
  have hFree : a • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (f s)) =
      vectorField (f s) := by
    funext k i
    simp only [weightAmp, vectorField, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_mul]
    calc
      _ = ((a : ℂ) * (c.hbar : ℂ)) * (Complex.I * (‖k‖ : ℂ) * f s k i) := by ring
      _ = _ := by rw [hScaleC]; ring
  have hVelocity : rate • vectorField (f s) + freeFlight (p s) g = a • d := by
    change rate • vectorField (f s) + freeFlight (p s) g =
      a • (rate • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (f s)) + r)
    rw [smul_add, smul_comm a rate, hFree, hInverse]
  exact ⟨by simpa only [← hVelocity] using high_flight_derivative hp hz (hw s) hg hDeriv,
    by simpa only [← hVelocity] using
      high_flight_weighted_derivative hp hz (hw s) (fun u => hw u 1) hgW hDerivW⟩

end QG.Scalar.Fields
