import QG.Scalar.Dynamics.Radiation.Counting.ClosingListFixedPrices
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetSplit

/-! Closing-list limits on one return, with a specified large-count regime. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The closing-list limits use one classical return, with the divergent-count law on
the vacuum for signals satisfying `P`. -/
def VacuumLimits (w : Field x) (e : Canonical.Background x)
    (P : (ℕ → ℝ) → (ℕ → ℝ) → Prop) : Prop :=
  (∀ T > (0 : ℝ), ∀ y, Amplitude y → ∀ ε > (0 : ℝ),
    ∃ d r, Forward d ∧ duration d = T ∧ closing c d ∧ Canonical.ReturnWave e d r ∧
      normAmp (toEnergy c r - y) < ε ∧ (TensorOnly y → scalarList c d)) ∧
  ∀ d, closing c d → ∃ r, Canonical.ReturnWave e d r ∧ (scalarList c d → TensorOnly r) ∧
    ∀ L b, SmallSignal L b →
    (Tendsto (countScale L b) atTop atTop → P L b → VacuumMany w d r L b) ∧
    (∀ s, Tendsto (countScale L b) atTop (𝓝 s) → Poisson w d r L b s) ∧
    (BoundedCounts L b → ∃ γ, (∀ v, Outgoing w d r L b γ 0 v) ∧
      (∀ m ≥ (0:ℝ), ∃ q ≥ (0:ℝ), ∀ v ∈ (x.F.energy.power q).domain, Outgoing w d r L b γ m v)) ∧
    (scalarList c d → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b)

theorem vacuumLimits_of_pulses (w : Field x) (e : Canonical.Background x)
    (P : (ℕ → ℝ) → (ℕ → ℝ) → Prop) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (hf : Assigned x f) (hFactors : Canonical.FactorBounds f)
    (low : lowIdentity x.F.energy (spectralComparison x)) (pulse : PulseComparisons w e)
    (rare : ∀ {d r}, closing c d → Canonical.ReturnWave e d r → scalarList c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b)
    (many : ∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        P L b → VacuumMany w d r L b) :
    VacuumLimits w e P := by
  refine ⟨fun T hT y hy ε hε => returnWave_density e hT hy hε, ?_⟩
  intro d hd
  obtain ⟨r, hr⟩ := returnWave_of_closing e d hd
  refine ⟨r, hr, fun h => ScalarParity.return_wave_tensorOnly h hr, ?_⟩
  intro L b hs
  have fixed (hb : BoundedCounts L b) :=
    pulse.fixed_outgoing A S B hx hF hf hFactors hs.1 hb hd low hr
  refine ⟨fun hTop hP => many hd hr hs hTop hP, ?_, ?_, fun hScalar hZero => rare hd hr hScalar hs hZero⟩
  · intro s hCount
    obtain ⟨_, _, _, poisson⟩ := fixed (boundedCounts_of_tendsto hCount)
    exact poisson s hCount
  · intro hb
    obtain ⟨γ, hZero, hOrders, _⟩ := fixed hb
    exact ⟨γ, hZero, hOrders⟩

theorem VacuumLimits.mono {w : Field x} {e : Canonical.Background x}
    {P Q : (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (h : VacuumLimits w e P) (sub : ∀ L b, SmallSignal L b → Q L b → P L b) :
    VacuumLimits w e Q := by
  obtain ⟨density, limits⟩ := h
  refine ⟨density, ?_⟩
  intro d hd
  obtain ⟨r, hr, tensor, regimes⟩ := limits d hd
  refine ⟨r, hr, tensor, ?_⟩
  intro L b hs
  obtain ⟨many, poisson, outgoing, rare⟩ := regimes L b hs
  exact ⟨fun hTop hQ => many hTop (sub L b hs hQ), poisson, outgoing, rare⟩

end QG.Scalar.Dynamics.Radiation
