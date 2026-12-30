import QG.Scalar.Fields.Returns.Laws.Recentre
import QG.Scalar.Fields.Returns.Laws.FiniteCounts

/-! The two counting regimes on one return coefficient. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c} (w : Field x) (d : History)
  {r : Amp} {L b : ℕ → ℝ}

theorem exitLaw_probability (L b : ℝ) : IsProbabilityMeasure (exitLaw w d L b) := by
  let : IsFiniteMeasure (exitLaw w d L b) := x.C.charge.finite _
  have hm : (exitLaw w d L b).real Set.univ = 1 := by
    rw [exitLaw, lawMass, LinearIsometryEquiv.norm_map, vacuum_norm, one_pow]
  exact ⟨by rw [← ofReal_measureReal, hm, ENNReal.ofReal_one]⟩

/-- The deterministic centre may include the full nonlinear drift. Only
the mixed moments about that centre are needed from the dynamics. -/
theorem many_of_moments (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    (hL : Tendsto L atTop atTop)
    (hc : ∀ v ∈ (x.F.energy.power (5/3)).domain, LargeCharge w d r L b v)
    (C : ℕ → Four)
    (hm : ∀ ν : Measure Four, IsProbabilityMeasure ν →
      (∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) →
      ChargeMomentConvergence (fun n => (exitLaw w d (L n) (b n)).map
        (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν) :
    Many w d r L b := by
  obtain ⟨ν,hν,hg⟩ := charge_gaussian c hr he
  exact ⟨hc, fun h => many_half_energy w d hL h.1 h.2
    (hc x.o (vacuum_power x _).choose), ν, hν, hg, weakMoments_recentred
      (fun n => exitLaw_probability w d (L n) (b n)) c r hg b C (hm ν hν hg)⟩

theorem boundedCounts_of_tendsto {s : ℝ} (hs : Tendsto (countScale L b) atTop (𝓝 s)) :
    BoundedCounts L b := by
  obtain ⟨B,hB⟩ := hs.bddAbove_range
  exact ⟨B, fun n => hB (Set.mem_range_self n)⟩

/-- Specialize the common-phase outgoing estimate to the vacuum at all
integer graph orders, including the zero-count endpoint. -/
theorem poisson_of_bounded_counts (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hc : lowIdentity x.F.energy (spectralComparison x))
    (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) (hL : Tendsto L atTop atTop)
    (ho : BoundedCounts L b → ∃ γ, ∀ m : ℝ, 0 ≤ m →
      ∀ v ∈ (x.F.energy.power (5*m/3)).domain, Outgoing w d r L b γ m v)
    {s : ℝ} (hs : Tendsto (countScale L b) atTop (𝓝 s)) : Poisson w d r L b s := by
  obtain ⟨γ,hγ⟩ := ho (boundedCounts_of_tendsto hs)
  exact poisson_of_outgoing w d S hF hc hr he hL hs (γ := γ)
    (fun m => hγ m (Nat.cast_nonneg m) x.o (vacuum_power x _).choose)

end QG.Scalar.Fields
