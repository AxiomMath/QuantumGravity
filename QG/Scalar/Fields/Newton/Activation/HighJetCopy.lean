import QG.Scalar.Fields.Newton.Activation.HighJetSandwich
import QG.Scalar.Fields.Newton.Activation.NewtonCopyColumn

/-! Jets for the ordered slack gate, one soft copy and the signed two-copy correction. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

variable {c : Constants} {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}

/-- The lower step surrounds the evaluated slack polynomial before the
cosine surrounds the resulting operator. -/
theorem high_jet_gate (hL : Tendsto L atTop atTop) (hI : IsCompact I)
    {p : ℕ → Polynomial ℝ} {Slack J K Step : ℕ → Op completedHilbert}
    {m j k step : ℕ → Amp → ℝ}
    (hJ : HighJet c I L y J j) (hK : HighJet c I L y K k)
    (hStep : HighJet c I L y Step step)
    (hEval : HighJet c I L y (fun n => Polynomial.aeval (Slack n) (p n))
      (fun n f => (p n).eval (m n f))) :
    HighJet c I L y (fun n => movingOrderedWait_slackGate (p n) (Slack n) (J n) (K n) (Step n))
      (fun n f => j n f ^ 2 + k n f * step n f * (p n).eval (m n f) * step n f * k n f) := by
  have hInner := hStep.sandwich hEval hL hI
  have hOuter := hK.sandwich hInner hL hI
  have hGate := (hJ.square hL hI).add hOuter hL
  refine hGate.congr (Eventually.of_forall fun n => ⟨?_, ?_⟩)
  · simp only [movingOrderedWait_slackGate, pow_two, mul_assoc]
  · intro f
    simp only [Pi.add_apply]
    ring

/-- The complement sandwiches the mass in the damping term. The gate
sandwiches the biased mass and the two energy insertions. -/
theorem high_jet_copy (hL : Tendsto L atTop atTop) (hI : IsCompact I)
    {bias gamma beta : ℕ → ℝ} {M W A E₀ Eν : ℕ → Op completedHilbert}
    {m w a e₀ eν : ℕ → Amp → ℝ}
    (hm : HighJet c I L y M m) (hw : HighJet c I L y W w) (ha : HighJet c I L y A a)
    (he₀ : HighJet c I L y E₀ e₀) (heν : HighJet c I L y Eν eν)
    (hBias : subpower atTop (Real.log ∘ L) bias 0)
    (hGamma : subpower atTop (Real.log ∘ L) gamma 0)
    (hBeta : subpower atTop (Real.log ∘ L) beta 0) :
    HighJet c I L y
      (fun n => movingOrderedWait_softCopy (bias n) (gamma n) (beta n) (M n) (W n) (A n) (E₀ n) (Eν n))
      (fun n f => newtonCopyValue (bias n) (gamma n) (beta n) (m n f) (w n f) (a n f) (e₀ n f) (eν n f)) := by
  have hComplement := (HighJet.one hL).sub hw hL hI
  have hDamping := (hComplement.sandwich hm hL hI).smul hL hI hGamma
  have hEnergy := ha.sandwich heν hL hI
  have hBiasedMass := hm.smul hL hI hBias
  have hGuard := he₀.smul hL hI hBeta
  have hMiddle := ((hBiasedMass.sub hGuard hL hI).sub hEnergy hL hI)
  have hOuter := hw.sandwich hMiddle hL hI
  have hCopy := (hm.sub hDamping hL hI).add hOuter hL
  refine hCopy.congr (Eventually.of_forall fun n => ⟨rfl, ?_⟩)
  intro f
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, newtonCopyValue]

/-- The sine sandwiches the difference of the two copies in the signed correction. -/
theorem high_jet_soft (hL : Tendsto L atTop atTop) (hI : IsCompact I)
    {J First Second : ℕ → Op completedHilbert} {j t u : ℕ → Amp → ℝ}
    (hsine : HighJet c I L y J j) (hFirst : HighJet c I L y First t)
    (hSecond : HighJet c I L y Second u) :
    HighJet c I L y (fun n => movingOrderedWait_soft (J n) (First n) (Second n))
      (fun n f => t n f + (1/7 : ℝ) * j n f ^ 2 * (t n f - u n f)) := by
  have hDifference := hFirst.sub hSecond hL hI
  have hCorrection := (hsine.sandwich hDifference hL hI).smul hL hI
    (high_subpower_const (Real.tendsto_log_atTop.comp hL) (1/7 : ℝ))
  have hSoft := hFirst.add hCorrection hL
  refine hSoft.congr (Eventually.of_forall fun n => ⟨rfl, ?_⟩)
  intro f
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

end QG.Scalar.Fields
