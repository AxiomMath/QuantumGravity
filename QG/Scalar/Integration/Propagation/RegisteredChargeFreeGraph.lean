import QG.Scalar.Fields.Transfers.MovingEnergyCoreColumns
import QG.Scalar.Fields.Transfers.MovingEnergyDilation
import QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation

/-! The first centered free-energy graph on the dilated coherent column. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private moving_coherent_energy_action from QG.Scalar.Fields.Transfers.MovingCoherentEnergyStep

set_option autoImplicit false

/-- The first centered free insertion after displacement and physical dilation
has its linear Stone column at order `L⁻¹` and free column at order `L⁻²`. -/
theorem charge_free_graph {H : Hilbert} (S : Sectors H) (c : Constants) {L : ℝ}
    (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) (hf₁ : Amplitude (weightAmp (labelWeight 1) f))
    (hw : Amplitude (weightAmp (freeEnergyFrequency c.hbar) f))
    (hw₁ : Amplitude (weightAmp (freeEnergyFrequency c.hbar) (weightAmp (labelWeight 1) f)))
    {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • ordinaryFreeEnergyLinearLabel c.hbar f)))
    {v d z : H.E}
    (hd : Graph (S.fock c.hbar).energy.operator v d)
    (hz : Graph X.operator v z) :
    let P := (S.fock c.hbar).energy
    let a := (pairAmp f (weightAmp (freeEnergyFrequency c.hbar) f)).re
    let U (w : H.E) := S.scaling L (S.displacement (L • f) w)
    Graph (P.mult (fun t => ((t / L - a : ℝ) : ℂ)))
      (U v) (U (((L⁻¹ : ℝ) : ℂ) • z + ((L⁻¹ : ℝ) : ℂ)^2 • d)) := by
  intro P a U
  let D := S.displacement (L • f)
  let V := S.scaling L
  let q (t : ℝ) := ((L⁻¹ ^ 2 * t - a : ℝ) : ℂ)
  let k (t : ℝ) := L * t
  let w : H.E := ((L⁻¹ : ℝ) : ℂ) • z + ((L⁻¹ : ℝ) : ℂ)^2 • d
  have hu : Graph (P.power 1) v (d+v) := (powerOne P _ _).mpr hd
  have hFirst : Graph (P.mult q) (D v) (D w) := by
    have h := moving_coherent_energy_action S c.quantum hf hf₁ hw hw₁ hX (inv_pos.mpr hL) hu hd hz
    simp only [inv_inv] at h
    have h' : Graph (P.mult q) (D v) (D ((L⁻¹ : ℝ)^2 • d + (L⁻¹ : ℝ) • z)) := h
    have hVector : (L⁻¹ : ℝ)^2 • d + (L⁻¹ : ℝ) • z = w := by
      dsimp only [w]
      rw [← Complex.ofReal_pow, Complex.coe_smul, Complex.coe_smul, add_comm]
    exact hVector ▸ h'
  have hq : Measurable q := by fun_prop
  have hk : Measurable k := measurable_const.mul measurable_id
  have hLaw (x : H.E) : P.law (V.symm x) = (marginal P hk).spectral.law x :=
    moving_free_energy_dilation_law c S hL x
  have hMoved := (transferGraph hLaw hq (V (D v)) (V (D w))).mpr
    (by simpa only [V.symm_apply_apply] using hFirst)
  have hSymbol : q ∘ k = (fun t : ℝ => ((t / L - a : ℝ) : ℂ)) := by
    funext t
    change ((L⁻¹ ^ 2 * (L * t) - a : ℝ) : ℂ) = _
    rw [show L⁻¹ ^ 2 * (L * t) = t / L by field_simp]
  rw [marginalGraph P hk hq, hSymbol] at hMoved
  exact hMoved

end QG.Scalar.Integration.RegisteredQuiet
