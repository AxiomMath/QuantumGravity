import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

/-! Fixed incident orders for bounded-count outgoing and Poisson limits. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private graphBound_cis from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
open private outgoing_graph_of_norm outgoing_graph_sub
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingBoundedCounts

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The same outgoing phase gives the norm limit on every vector and the limit at each
positive graph order on a fixed incident domain. The vacuum then gives the Poisson law. -/
theorem closingList_fixed_outgoing (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (low : lowIdentity x.F.energy (spectralComparison x))
    {e : Canonical.Background x} {d : History} {r : Amp} (hr : Canonical.ReturnWave e d r)
    {L b γ : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (hNorm : ClosingListNorm w d r L b γ)
    (full : ClosingListGlobalPrices x.F.energy (comovingExit w d L b)) :
    (∀ v, Outgoing w d r L b γ 0 v) ∧
    (∀ m ≥ (0:ℝ), ∃ q ≥ (0:ℝ), ∀ v ∈ (x.F.energy.power q).domain, Outgoing w d r L b γ m v) ∧
    (∀ s, Tendsto (countScale L b) atTop (𝓝 s) → Poisson w d r L b s) := by
  have hZero (v : x.H.E) : Outgoing w d r L b γ 0 v := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hNorm v) ε hε] with n hn
    change x.F.energy.graphBound 0
      (rareReturnOutgoingActual w d L b γ n v - rareReturnOutgoingOrdinary x d r L b n v) ε
    rw [dist_zero_right] at hn
    exact ⟨_, (powerZero x.F.energy _ _).mpr rfl, hn.le⟩
  have hEnergy := (freeOrbit x.F c.quantum).positive
  have ordinary := rareReturn_outgoing_ordinary_bound d r L b
    (rareReturn_outgoing_ordinary_integer_of_returnWave d L b hL hb S hF hr)
  have outgoing : ∀ m ≥ (0:ℝ), ∃ q ≥ (0:ℝ),
      ∀ v ∈ (x.F.energy.power q).domain, Outgoing w d r L b γ m v := by
    intro m hm
    have hp : 0 ≤ m+1 := by positivity
    obtain ⟨q, C, _, hActual⟩ := full (m+1) hp
    obtain ⟨D, _, hOrdinary⟩ := ordinary (m+1) hp
    refine ⟨max q (m+1), hp.trans (le_max_right _ _), ?_⟩
    intro v hv
    obtain ⟨z, hz⟩ := graphExists.mp hv
    obtain ⟨u, hu, _⟩ := powerMono hEnergy (le_max_left q (m+1)) hz
    obtain ⟨y, hy, _⟩ := powerMono hEnergy (le_max_right q (m+1)) hz
    have hBound : ∀ᶠ n in atTop, x.F.energy.graphBound (m+1)
        (rareReturnOutgoingActual w d L b γ n v - rareReturnOutgoingOrdinary x d r L b n v)
        (C * ‖u‖ + D * ‖y‖) := by
      filter_upwards [hActual, hOrdinary] with n hA hO
      exact outgoing_graph_sub x.F.energy (graphBound_cis (-γ n) (hA v u hu)) (hO v y hy)
    exact outgoing_graph_of_norm x.F.energy hEnergy hm (hNorm v) hBound
  refine ⟨hZero, outgoing, ?_⟩
  intro s hs
  refine poisson_of_outgoing w d S hF low hr.1 hr.2.1 hL hs (γ := γ) ?_
  intro m
  obtain ⟨q, _, hq⟩ := outgoing m (Nat.cast_nonneg m)
  exact hq x.o (vacuum_power x q).choose

end QG.Scalar.Dynamics.Radiation
