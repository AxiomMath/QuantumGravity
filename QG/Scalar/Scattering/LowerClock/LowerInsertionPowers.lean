import QG.Scalar.Scattering.LowerClock.LowerTotalClip
import QG.Scalar.Scattering.LowerClock.LowerSpliceClip
import QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

/-! Joint graph bounds for the insertion stored in the canonical lower clock. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
open private flow_run_eq_of_splice from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- Every lower clock on a common small interval obeys the energy and joint
number-energy bounds at every signed flow parameter. -/
theorem FullCollisionCoreBounds.exists_lowerInsertion_graphs
    (h : FullCollisionCoreBounds p A) (ϑ : LogMass.Cutoff) (d : ActiveBands.Data)
    (hrows : LowerOrdinaryRows h.fullSignedPackets A) (hr : OrdinaryBandReserve p A) :
    let x' := h.fullSignedRealization
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ L : LowerClock.Data h.fullSignedPackets A ϑ d B,
      ∀ s : ℝ, GraphControl x'.F.energy (L.insert.run s) ∧ DS.jointPowers x'.F (L.insert.run s) := by
  let x' := h.fullSignedRealization
  let g := h.fullSignedRealization_generator
  obtain ⟨δ, hδ, C, hC, hsmall⟩ := lowerClock_full_smallGraph h hr
  obtain ⟨E₀, hE₀, hangular⟩ := exists_lowerClockGatedOperator h.fullSignedPackets A ϑ d
    h.ratio_eq h.mark_radius hrows
  refine ⟨min E₀ (min δ 1), lt_min hE₀ (lt_min hδ zero_lt_one), ?_⟩
  intro B hB L s
  obtain ⟨G⟩ := hangular B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  let T := L.total
  have hT : star T.op = -T.op := UpperClock.carrier_star_eq_neg T
  obtain ⟨V, hV, hgate, hrel⟩ := exists_lowerClock_spliceCorrection g T hT G hC hsmall
    ⟨hB.1, hB.2.trans (min_le_right _ _)⟩
  let F := h.lowerClockInsertion T hT B V hV
  have hF : F.entries (LowerClock.splice h.fullSignedPackets A ϑ d B T.op) := by
    intro N D u v y hu hv hNu hNv hy
    let u' : collisionCoreSubmodule x' := ⟨u, N, D, hu, hNu⟩
    let v' : collisionCoreSubmodule x' := ⟨v, N, D, hv, hNv⟩
    have he := hy.unique (h.lowerClockSpliceGroup_derivative T hT B V hV u')
    apply (lowerClock_splice_iff_action g T G h.ratio_eq h.mark_radius hrows N u' v' hNu hNv _).mpr
    rw [hrel, he]
  have hsame : L.insert.run = F.run := flow_run_eq_of_splice L.insert F L.lifted hF
  rw [hsame]
  exact h.lowerClockInsertion_graphs_of_totalClip T hT G hrows hB.1.le V hV hgate hrel
    (lowerTotalClip (installedBounds h) g hr T hT hB.1.le) s

end QG.Scalar.Scattering
