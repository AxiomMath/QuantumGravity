import QG.Canonical.CarrierLabels
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLabel

/-! Smooth energy validity of moving weighted label jets. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

theorem label_to_energy_bound (c : Constants) {a : Amp} (ha : Amplitude a) (j : ℕ)
    (hWeighted : Amplitude (weightAmp (labelWeight (j + 1)) a)) :
    X j (toEnergy c a) ∧ xNorm j (toEnergy c a) ≤
      Real.sqrt c.hbar * normAmp (weightAmp (labelWeight (j + 1)) a) := by
  let w (k : Space3) := bracket k ^ j * Real.sqrt (c.hbar * ‖k‖)
  have hw : Measurable w := by unfold w bracket; fun_prop
  have hBudget := weightAmp_budget ha hw hWeighted (Real.sqrt_nonneg c.hbar)
    (fun k => by
      rw [abs_of_nonneg (show 0 ≤ w k by unfold w bracket; positivity),
        abs_of_nonneg (labelWeight_nonneg (j + 1) k)]
      exact Canonical.CarrierLabels.phaseBound c j k)
  have hWeight : xWeight j (toEnergy c a) = weightAmp w a := by
    funext k
    simp only [xWeight, toEnergy, weightedAmp, smul_smul, weightAmp, w, Complex.coe_smul]
  simpa only [X, xNorm, hWeight] using hBudget

/-- A weighted label jet supplies smooth energy amplitudes on its local parameter range. -/
theorem ScaleLabelJet.smooth {L : ℕ → ℝ} {y : ℕ → ℝ → Amp} {c : Constants}
    (hy : ScaleLabelJet L (fun n t => toAmp c (y n t))) :
    ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), SmoothEnergy (y n t) := by
  have hValid := hy.valid
  obtain ⟨hBase, d, e, r, hd, he, hr⟩ := hy
  filter_upwards [hBase.valid, hd.valid, he.valid, hr, hValid] with n hn hdn hen hrn hValidn
  filter_upwards [hrn.1, hValidn] with t ht ha
  intro j
  let a := toAmp c (y n t)
  have hWeighted : Amplitude (weightAmp (labelWeight (j + 1)) a) := by
    let q := toAmp c (y n 0) + t • d n + t^2 • e n + t^3 • r n t
    have hEq : weightAmp (labelWeight (j + 1)) a =ᵐ[volume] weightAmp (labelWeight (j + 1)) q :=
      ht.2.2.mono fun k hk => by simp only [a, q, weightAmp, hk]
    apply (amplitude_congr hEq).mpr
    simp only [q, weighted_amp_add, weightAmp_real_smul]
    exact amplitude_add (amplitude_add (amplitude_add (hn.2 (j + 1))
      (line_valid (hdn.2 (j + 1)) t)) (line_valid (hen.2 (j + 1)) (t^2)))
      (line_valid (ht.2.1 (j + 1)) (t^3))
  exact X_ae (label_to_energy_bound c ha j hWeighted).1 (toEnergy_toAmp c (y n t))

end QG.Scalar.Fields
