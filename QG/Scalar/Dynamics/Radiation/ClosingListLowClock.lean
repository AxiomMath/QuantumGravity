import QG.Scalar.Dynamics.Radiation.Counting.PulseLaws
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetSplit
import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeHigh

/-! Return clauses for the regime in which the stage-weighted clock vanishes. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false

/-- The density, vanishing-clock large-count, and bounded-count limits use one return
for each closing history. -/
def LowClockLimits {c : Constants} {x : Realized c} (W : Canonical.RadialDelay.Windows)
    (w : Field x) (e : Canonical.Background x) : Prop :=
  (∀ T > (0 : ℝ), ∀ y, Amplitude y → ∀ ε > (0 : ℝ),
    ∃ d r, Forward d ∧ duration d = T ∧ closing c d ∧ Canonical.ReturnWave e d r ∧
      normAmp (toEnergy c r - y) < ε ∧ (TensorOnly y → scalarList c d)) ∧
  ∀ d, closing c d → ∃ r, Canonical.ReturnWave e d r ∧ (scalarList c d → TensorOnly r) ∧
    ∀ L b, SmallSignal L b →
    (Tendsto (countScale L b) atTop atTop →
      Tendsto (fun n => (b n)^2 * (1+(W.stage ((L n)^5):ℝ))) atTop (𝓝 0) → Many w d r L b) ∧
    (∀ s, Tendsto (countScale L b) atTop (𝓝 s) → Poisson w d r L b s) ∧
    (BoundedCounts L b → ∃ γ, ∀ m : ℝ, 0 ≤ m →
      ∀ v ∈ (x.F.energy.power (5*m/3)).domain, Outgoing w d r L b γ m v) ∧
    (scalarList c d → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b)

private theorem lowClockLimits_of_pulses {c : Constants} {x : Realized c}
    (W : Canonical.RadialDelay.Windows) (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (low : lowIdentity x.F.energy (spectralComparison x))
    (pulse : PulseComparisons w e) (shift : PhysicalShift w)
    (rare : ∀ {d r}, closing c d → Canonical.ReturnWave e d r → scalarList c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b)
    (large : ∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        Tendsto (fun n => (b n)^2 * (1+(W.stage ((L n)^5):ℝ))) atTop (𝓝 0) →
        LargeExit w d r L b) :
    LowClockLimits W w e := by
  refine ⟨fun T hT y hy ε hε => returnWave_density e hT hy hε, ?_⟩
  intro d hd
  obtain ⟨r, hr⟩ := returnWave_of_closing e d hd
  refine ⟨r, hr, fun h => ScalarParity.return_wave_tensorOnly h hr, ?_⟩
  intro L b hs
  have outgoing (hb : BoundedCounts L b) :
      ∃ γ, ∀ m : ℝ, 0 ≤ m →
        ∀ v ∈ (x.F.energy.power (5*m/3)).domain, Outgoing w d r L b γ m v :=
    closingList_outgoing_of_pulses w e S hF hs.1 hb
      (pulse hs.1 hb) (shift.bounded hs.1 hb) hd hr
  refine ⟨?_, ?_, outgoing, fun hScalar hZero => rare hd hr hScalar hs hZero⟩
  · intro hTop hClock
    obtain ⟨hCharge, C, hMoment⟩ := large hd hr hs hTop hClock
    exact many_of_moments w d hr.1 hr.2.1 hs.1 hCharge C hMoment
  · intro s hCount
    exact poisson_of_bounded_counts w d S hF low hr.1 hr.2.1 hs.1 outgoing hCount

end QG.Scalar.Dynamics.Radiation
