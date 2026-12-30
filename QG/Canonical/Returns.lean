import QG.ScalarModel.Radiation
import QG.Canonical.Evolution

/-! Theorem 4 · One classical return for the sharp graph estimates, radiation limits and
rare-event test. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Radiation
variable {c : Constants} {x : Realized c}

def ReturnWave (e : Background x) (d : History) (r : Amp) : Prop :=
  Amplitude r ∧ SmoothEnergy (toEnergy c r) ∧ ∀ n, ∃ B, ∀ᶠ b in 𝓝[≠] (0 : ℝ),
    let y := follow e (scaled b d)
    let u := y - b ^ 2 • toEnergy c r
    Regular e (scaled b d) ∧ Amplitude (toAmp c u) ∧ X n u ∧
      normAmp (toAmp c u) + xNorm n u ≤ B * |b| ^ 3

variable (w : Field x) (e : Background x)

def SharpReturns : Prop :=
  (∀ q ∈ Set.Ico (0 : ℝ) (5/3), ∃ d r L b, closing c d ∧ ReturnWave e d r ∧
    SmallSignal L b ∧ Tendsto (countScale L b) atTop atTop ∧
    ∃ v ∈ (x.F.energy.power q).domain, ¬ LargeCharge w d r L b v) ∧
  ∀ m > (0 : ℝ), ∀ q ∈ Set.Ico (0 : ℝ) (5*m/3), ∃ d r L b,
    closing c d ∧ ReturnWave e d r ∧ SmallSignal L b ∧ BoundedCounts L b ∧
    ∀ γ, ∃ v ∈ (x.F.energy.power q).domain, ¬ Outgoing w d r L b γ m v

def Radiation : Prop :=
  SharpReturns w e ∧
  (∀ T > (0 : ℝ), ∀ y, Amplitude y → ∀ ε > (0 : ℝ),
    ∃ d r, Forward d ∧ duration d = T ∧ closing c d ∧ ReturnWave e d r ∧
      normAmp (toEnergy c r - y) < ε ∧ (TensorOnly y → scalarList c d)) ∧
  ∀ d, closing c d → ∃ r, ReturnWave e d r ∧ (scalarList c d → TensorOnly r) ∧
    ∀ L b, SmallSignal L b →
    (Tendsto (countScale L b) atTop atTop → Many w d r L b) ∧
    (∀ s, Tendsto (countScale L b) atTop (𝓝 s) → Poisson w d r L b s) ∧
    (BoundedCounts L b → ∃ γ, ∀ m : ℝ, 0 ≤ m →
      ∀ v ∈ (x.F.energy.power (5*m/3)).domain, Outgoing w d r L b γ m v) ∧
    (scalarList c d → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b)

end Radiation

end QG.Canonical
