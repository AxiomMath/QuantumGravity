import QG.Scalar.Integration.Propagation.RegisteredChargeFreeGraph
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! The exact free-energy graph in displaced and scaled coordinates. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Integration
open private freeEnergyFrequency_measurable from QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation
open private center_budget weightAmp_budget labelWeight_nonneg frequency_labelWeight_le
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

/-- After displacement and scaling the free graph is the sum of the
coherent scalar, the linear Stone column, and the inverse-scaled free column. -/
theorem newton_free_exact {c : Constants} {H : Hilbert} (S : Sectors H) {L : ℝ}
    (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f)) {X : Spectrum H}
    (hX : Stone X (fun t => S.displacement
      (t • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f))))
    {v d l : H.E} (hd : Graph (S.fock c.hbar).energy.operator v d)
    (hl : Graph X.operator v l) :
    let U := (S.displacement (L • f)).trans (S.scaling L)
    let a := (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re
    Graph (S.fock c.hbar).energy.operator (U v) (U ((L * a) • v + l + L⁻¹ • d)) := by
  intro U a
  let E := (S.fock c.hbar).energy
  let W := freeEnergyFrequency c.hbar
  have hw : Amplitude (weightAmp W f) :=
    (center_budget c.quantum.le hf (by decide : 0 < (1 : ℕ)) (hfW 1)).1
  have hw₁ : Amplitude (weightAmp W (weightAmp (labelWeight 1) f)) := by
    have hProduct : weightAmp W (weightAmp (labelWeight 1) f) =
        weightAmp (fun k => W k * labelWeight 1 k) f := by
      funext k
      simp only [weightAmp, smul_smul, Complex.ofReal_mul]
    rw [hProduct]
    refine (weightAmp_budget (w := fun k => W k * labelWeight 1 k) hf
      ((freeEnergyFrequency_measurable c.hbar).mul (LabelBounds.measurable_labelWeight 1))
      (hfW 2) c.quantum.le fun k => ?_).1
    have hNonneg : 0 ≤ W k := mul_nonneg c.quantum.le (norm_nonneg k)
    rw [abs_of_nonneg (mul_nonneg hNonneg (labelWeight_nonneg 1 k)),
      abs_of_nonneg (labelWeight_nonneg 2 k)]
    exact frequency_labelWeight_le c.quantum.le (by decide) k
  let ψ (t : ℝ) : ℂ := (t / L - a : ℝ)
  have hψ : Measurable ψ := ((measurable_id.div_const L).sub_const _).complex_ofReal
  let y : H.E := (L⁻¹ : ℝ) • l + (L⁻¹ : ℝ)^2 • d
  have hCentered : Graph (E.mult ψ) (U v) (U y) := by
    have h := RegisteredQuiet.charge_free_graph S c hL hf (hfW 1) hw hw₁ hX hd hl
    change Graph (E.mult ψ) (U v) (U (((L⁻¹ : ℝ) : ℂ) • l + ((L⁻¹ : ℝ) : ℂ)^2 • d)) at h
    simpa only [y, ← Complex.ofReal_pow, Complex.coe_smul] using h
  have hShift := graphAdd measurable_const hψ (graphConst E (U v) (a : ℂ)) hCentered
  have hScaled := graphSmul (measurable_const.add hψ) hShift (L : ℂ)
  have hSymbol : (L : ℂ) • ((fun _ => (a : ℂ)) + ψ) = freq := by
    funext t
    change (L : ℂ) * ((a : ℂ) + ((t / L - a : ℝ) : ℂ)) = (t : ℂ)
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul, show a + (t / L - a) = t / L by ring,
      mul_comm L, div_mul_cancel₀ _ hL.ne']
  have hVector : (L : ℂ) • ((a : ℂ) • U v + U y) = U ((L * a) • v + l + L⁻¹ • d) := by
    rw [← map_smul, ← map_add, ← map_smul, Complex.coe_smul, Complex.coe_smul]
    congr 1
    have hScalar : L * (L⁻¹)^2 = L⁻¹ := by
      rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    dsimp only [y]
    rw [smul_add, smul_smul, smul_add, smul_inv_smul₀ hL.ne', smul_smul, hScalar, add_assoc]
  rw [hSymbol, hVector] at hScaled
  exact hScaled

end QG.Scalar.Fields
