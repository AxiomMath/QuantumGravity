import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetSplit
import QG.Canonical.RadialDelay

/-! Split the divergent-count exit into two clock regimes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Extract further subsequences on which the nonnegative clock tends to
zero or has an eventual positive lower bound. -/
theorem largeExit_of_clock (w : Field x) (d : History) (r : Amp)
    (W : Canonical.RadialDelay.Windows) {L b : ℕ → ℝ}
    (hs : SmallSignal L b) (ht : Tendsto (countScale L b) atTop atTop)
    (hb : subpower atTop L (fun n => |b n|⁻¹) 0)
    (h : ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
      subpower atTop L (fun n => |b n|⁻¹) 0 →
      (Tendsto (fun n => (b n)^2*(1+(W.stage ((L n)^5):ℝ))) atTop (𝓝 0) ∨
        (∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ (b n)^2*(1+(W.stage ((L n)^5):ℝ)))) →
      LargeExit w d r L b) : LargeExit w d r L b := by
  apply largeExit_of_extraction w d r
  intro P hP
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hP
  have hφTop := hφ.tendsto_atTop
  let clock (n : ℕ) := (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))
  have hclock_nonneg (n : ℕ) : 0 ≤ clock n := by
    dsimp [clock]
    positivity
  have hExit (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop)
      (hClock : Tendsto (clock ∘ ψ) atTop (𝓝 0) ∨
        (∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ clock (ψ n))) :
      LargeExit w d r (L ∘ ψ) (b ∘ ψ) :=
    h ⟨hs.1.comp hψ, hs.2.comp hψ⟩ (ht.comp hψ)
      (fun ε hε => hψ.eventually (hb ε hε)) hClock
  by_cases hZero : Tendsto (clock ∘ φ) atTop (𝓝 0)
  · exact ⟨φ, hP, hExit φ hφTop (Or.inl hZero)⟩
  have hFreq : ∃ ε > (0:ℝ), ∃ᶠ n in atTop, ε ≤ clock (φ n) := by
    by_contra hNo
    apply hZero
    apply tendsto_order.2
    refine ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (hclock_nonneg (φ n)), ?_⟩
    intro ε hε
    exact (not_frequently.mp fun hFrequent => hNo ⟨ε,hε,hFrequent⟩).mono
      fun _ hn => lt_of_not_ge hn
  obtain ⟨ε, hε, hFreq⟩ := hFreq
  obtain ⟨ψ, hψ, hLower⟩ := extraction_of_frequently_atTop hFreq
  refine ⟨φ ∘ ψ, fun n => hP (ψ n), hExit _ (hφTop.comp hψ.tendsto_atTop) ?_⟩
  exact Or.inr ⟨ε, hε, Eventually.of_forall hLower⟩

end QG.Scalar.Dynamics.Radiation
