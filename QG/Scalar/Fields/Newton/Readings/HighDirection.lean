import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelSeparation
import QG.Boson.LabelBounds
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadAdditiveStone

/-! Uniqueness of the weighted direction and validity of the free direction. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Dynamics.Radiation
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private broad_additive_linear_budget from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadAdditiveStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000

/-- A representative identified by the line derivative has the same weighted
prices and Stone action as the original direction. -/
theorem NewtonJetLine.representative {H : Hilbert} {S : Sectors H} {J : Spectrum H}
    {f D : Amp} {t : Amp → ℝ} {U : Module.End ℂ (movingEnergyCore J)} {C : ℝ}
    (h : NewtonJetLine S f t D U C) {g : Amp} (hg : Amplitude g)
    (hd : ∀ u : Amp, Amplitude u → (∀ k, Amplitude (weightAmp (labelWeight k) u)) →
      HasDerivAt (fun r : ℝ => t (f + r • u)) (-2 * (pairAmp g u).im) 0) :
    NewtonJetLine S f t g U C := by
  have hEq : g =ᵐ[volume] D := by
    apply QG.Scalar.Laboratory.newton_label_separation (κ := 1) one_pos hg h.valid
    intro z
    have hv := amplitude_valid (h := 1) one_pos z
    have hw (k : ℕ) := weighted_amplitude_valid k one_pos z
    have he := (hd _ hv hw).unique (h.deriv _ hv hw)
    exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) he
  have hEqWeight (k : ℕ) : weightAmp (labelWeight k) g =ᵐ[volume] weightAmp (labelWeight k) D :=
    hEq.mono fun q hq => congrArg (fun a => (labelWeight k q : ℂ) • a) hq
  have hW (k : ℕ) := (amplitude_congr (hEqWeight k)).mpr (h.weighted k)
  refine ⟨hg, hW, ?_, ?_, hd⟩
  · rw [← ampLp_norm (hW 321), ampLp_congr (hW 321) (h.weighted 321) (hEqWeight 321),
      ampLp_norm (h.weighted 321)]
    exact h.price
  · intro X hX v
    have hDisp : (fun r : ℝ => S.displacement (r • g)) = (fun r : ℝ => S.displacement (r • D)) := by
      funext r
      apply S.displacement_congr (line_valid hg r) (line_valid h.valid r)
      exact hEq.mono fun q hq => congrArg (fun a => r • a) hq
    rw [hDisp] at hX
    exact h.stone X hX v

/-- The free energy multiplier yields an amplitude with every label weight
on a smooth energy input. -/
theorem high_free_line (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (hf : Amplitude (toAmp c y)) :
    let g := Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (toAmp c y)
    Amplitude g ∧ ∀ p, Amplitude (weightAmp (labelWeight p) g) := by
  intro g
  refine ⟨amplitude_smul Complex.I (broad_additive_free c hf (broad_positive_valid c hy hf 1)), ?_⟩
  intro p
  have hW (k : Space3) : |c.hbar * ‖k‖| ≤ 1 * (c.hbar * ‖k‖) := by
    rw [one_mul, abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg k))]
  exact (broad_additive_linear_budget (c := c) (j := p)
    (measurable_const.mul measurable_norm) zero_le_one hW hf le_rfl
    (broad_positive_valid c hy hf (p+1))).1

end QG.Scalar.Fields
