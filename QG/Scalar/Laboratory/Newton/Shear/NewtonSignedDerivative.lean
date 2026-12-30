import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelDerivative
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! The signed label velocity gives the unscaled energy equation. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- The scaled first-label derivative gives the physical energy derivative
with the free vector field and the signed sum of first variations. -/
theorem newton_signed_derivative (c : Constants) {L : ℝ} (hL : 0 < L)
    {f : ℝ → Amp} {u : ℝ} {I : Finset ℕ} {D : ℕ → Amp}
    (hf : ∀ s, Amplitude (f s)) (hw : ∀ s, Amplitude (weightAmp (labelWeight 1) (f s))) :
    let g := newtonSignedVelocity c (f u) L I D
    Amplitude g → Amplitude (weightAmp (labelWeight 1) g) →
    HasDerivAt (fun s => ampLp (weightAmp (labelWeight 1) (L • f s)))
      (ampLp (weightAmp (labelWeight 1) g)) u →
    let v := vectorField (toEnergy c (f u)) - (c.hbar⁻¹ : ℝ) • toEnergy c (∑ i ∈ I, D i)
    HasDerivAt (fun s => ampLp (toEnergy c (f s))) (ampLp v) u ∧ Amplitude v := by
  intro g hg hwg hd v
  have hEnergy (s : ℝ) : Amplitude (toEnergy c (f s)) :=
    (newton_label_lower_amplitudes c (hf s) (hw s)).1
  have hgEnergy : Amplitude (toEnergy c g) := (newton_label_lower_amplitudes c hg hwg).1
  have hScaled := (newton_label_derivative c hf hw hg hwg hd).2.1
  have hCurve : (fun s => ampLp (L • toEnergy c (f s))) =
      (fun s => L • ampLp (toEnergy c (f s))) :=
    funext fun s => ampLp_real_smul (hEnergy s) L
  rw [hCurve] at hScaled
  have hUnscaled := hScaled.fun_const_smul L⁻¹
  simp only [inv_smul_smul₀ hL.ne'] at hUnscaled
  have hEnergySmul (b : ℝ) (a : Amp) : toEnergy c (b • a) = b • toEnergy c a := by
    funext k
    simp only [toEnergy, weightedAmp, Pi.smul_apply]
    exact smul_comm _ _ _
  have hScale : L⁻¹ * (-(L / c.hbar)) = -c.hbar⁻¹ := by
    field_simp [hL.ne', c.quantum.ne']
  have hVelocity : L⁻¹ • toEnergy c g = v := by
    change L⁻¹ • toEnergy c (newtonSignedVelocity c (f u) L I D) = _
    rw [newtonSignedVelocity, hEnergySmul, smul_smul, hScale]
    change _ = vectorField (toEnergy c (f u)) - (c.hbar⁻¹ : ℝ) • toEnergy c (∑ i ∈ I, D i)
    funext k i
    simp only [toEnergy, weightedAmp, vectorField, QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel,
      QG.Scalar.Integration.freeEnergyFrequency, weightAmp, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul]
    have hℏ : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
    field_simp [hℏ]
    ring
  rw [← ampLp_real_smul hgEnergy, hVelocity] at hUnscaled
  exact ⟨hUnscaled, hVelocity ▸ line_valid hgEnergy L⁻¹⟩

end QG.Scalar.Laboratory
