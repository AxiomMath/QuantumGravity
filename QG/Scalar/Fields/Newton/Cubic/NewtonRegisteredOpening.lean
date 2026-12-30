import QG.Scalar.Fields.Newton.Cubic.NewtonEntry
import QG.Scalar.Fields.Newton.Cubic.NewtonKicks
import QG.Scalar.Integration.Experiments.RegisteredNewtonEntrance

/-! One physical opening on the restricted Einstein chart for both Theorem 7 experiments.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Paths Boson Witness QG.Approximation QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The calibrated opening and the applied graph on the four paths use the
same threshold, smaller chart, sectors and regular and particle maps. -/
theorem newton_registered_opening {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) (ho : QG.Scalar.Integration.RegisteredCutOrders (D.final F p o))
    (hl : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (h : NewtonPreparedEntry (D.factors F p o) (D.background F p o)
      (lateShear c) completedSectors whiteBasis) :
    D.OpeningResidual F p o ∧
      ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, QG.Scalar.Laboratory.PathOpeningGraph (D.field F p o) completedSectors l r := by
  have hf : Assigned (D.final F p o) (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have hp : Canonical.BH.protectedCentres (D.field F p o) (D.background F p o)
      (Barriers.threshold c (D.e.bound * D.e.small)) := D.centres F p o le_rfl
  refine ⟨?_, h.path hf ho _ rfl hp hl⟩
  have kicks := newton_kicks_of_unplaced hf ho _ _ _ _ _ rfl hp hl (h.opening hf rfl)
  intro z hz a
  obtain ⟨d, hd, hOpen⟩ := kicks z hz ((D.entrance z hz).2.1.trans_lt D.entranceSize.2) a
  refine ⟨d, hd, fun ε hε => ?_⟩
  filter_upwards [hOpen ε hε] with L hL u hu
  intro v _ hs y hy
  obtain ⟨g, hg, hN⟩ := hL u hu
  rw [graphUnique hy hg, hs.chartEnergy]
  exact hN

end QG.Scalar.Fields
