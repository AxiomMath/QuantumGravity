import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadShellBounds
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadControlled

/-! The fixed-order prices of the retained shells along a selected sequence of dates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

theorem broad_subpower_price {L A : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hA : subpower atTop L A 0) (K : ℝ) (j : ℕ) :
    subpower atTop L (fun n => K*(A n)^j) 0 := by
  have hConst (b : ℝ) : subpower atTop L (fun _ => b) 0 := by
    intro ε hε
    simpa only [Function.comp_apply, zero_add] using
      ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |b|
  have hPow (j : ℕ) : subpower atTop L (fun n => (A n)^j) 0 := by
    induction j with
    | zero => simpa only [pow_zero] using hConst 1
    | succ j ih => simpa only [pow_succ] using closing_pair_subpower_mul hL ih hA
  exact closing_pair_subpower_mul hL (hConst K) (hPow j)

def BroadPrices (w : SplittingWindows N c) (L : ℕ → ℝ) (y : ℕ → Amp) : Prop :=
  ∀ p : ℕ, ∃ B : ℕ → ℝ, subpower atTop L B 0 ∧
    ∀ᶠ n in atTop, BroadShellBounds w (L n) (y n) p (B n)

theorem BroadPrices.comp {L : ℕ → ℝ} {y : ℕ → Amp} (h : BroadPrices w L y) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : BroadPrices w (L ∘ φ) (y ∘ φ) := by
  intro p
  obtain ⟨B,hB,hA⟩ := h p
  exact ⟨B ∘ φ,fun ε hε => hφ.eventually (hB ε hε),hφ.eventually hA⟩

/-- A slow price at every order remains subpower along any selected dates. -/
theorem broad_prices {W : Windows} {j₀ : ℕ} {L : ℕ → ℝ} {t : ℝ} {y : ℕ → ℝ → Amp}
    (hw : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) (hL : Tendsto L atTop atTop)
    (hPay : ∀ᶠ r in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage r) ≤ r)
    (hy : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)))
    (hD : BroadExtra c L t y) {q : ℕ → ℝ} (hq : ∀ n, q n ∈ uIcc 0 t) :
    BroadPrices w L (fun n => y n (q n)) := by
  obtain ⟨B,hB,hShell⟩ := broad_shell_bounds hw hL hPay hy hD
  intro p
  refine ⟨B p,?_,hShell.mono fun n h => h _ (hq n) p⟩
  intro ε hε
  filter_upwards [hL.eventually_ge_atTop 1,hB p ε hε] with n hl h
  have hl' := zero_lt_one.trans_le hl
  exact h.trans (Real.rpow_le_rpow (Real.log_nonneg hl) (Real.log_le_self hl'.le)
    (by positivity))

end QG.Scalar.Dynamics.Radiation
