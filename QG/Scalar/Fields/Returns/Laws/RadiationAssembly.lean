import QG.Scalar.Fields.Returns.Laws.ClosingForceDensity
import QG.Scalar.Fields.Returns.Laws.Many
import QG.Scalar.Fields.Returns.Laws.ScalarClosingReturn

/-! Assemble the complete radiation statement using a single classical return. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The canonical density clause and classical return require no quantum
estimates. The bounded-count outgoing estimate also gives the Poisson law.
At large counts, the charge and moment estimates may use the nonlinear
deterministic centre. All the dynamical estimates use the same return. -/
theorem radiation_of_closing_estimates (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLow : lowIdentity x.F.energy (spectralComparison x))
    (hSharp : Canonical.SharpReturns w e)
    (hOutgoing : ∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → BoundedCounts L b →
        ∃ γ, ∀ m : ℝ, 0 ≤ m →
          ∀ v ∈ (x.F.energy.power (5*m/3)).domain, Outgoing w d r L b γ m v)
    (hLarge : ∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        (∀ v ∈ (x.F.energy.power (5/3)).domain, LargeCharge w d r L b v) ∧
        ∃ C : ℕ → Four, ∀ ν : Measure Four, IsProbabilityMeasure ν →
          (∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) →
          ChargeMomentConvergence (fun n => (exitLaw w d (L n) (b n)).map
            (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν)
    (hRare : ∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      scalarList c d → ∀ {L b}, SmallSignal L b →
        Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b) :
    Canonical.Radiation w e := by
  refine ⟨hSharp, fun T hT y hy ε hε => returnWave_density e hT hy hε, ?_⟩
  intro d hd
  obtain ⟨r, hr⟩ := returnWave_of_closing e d hd
  refine ⟨r, hr, fun h => ScalarParity.return_wave_tensorOnly h hr, ?_⟩
  intro L b hb
  refine ⟨?_, ?_, hOutgoing hd hr hb, fun hs h0 => hRare hd hr hs hb h0⟩
  · intro htop
    obtain ⟨hCharge, C, hMoment⟩ := hLarge hd hr hb htop
    exact many_of_moments w d hr.1 hr.2.1 hb.1 hCharge C hMoment
  · intro s hs
    exact poisson_of_bounded_counts w d S hF hLow hr.1 hr.2.1 hb.1
      (hOutgoing hd hr hb) hs

end QG.Scalar.Fields
