import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalLiveCarrier
import QG.Scalar.Integration.Operations.InstalledDyadicClockSchedule

/-! The common dyadic schedule pays the physical live polygon floor before any key is chosen. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH QG.Canonical.ClockMargins

/-- Raise only the low-energy floor and install its exact square partition. -/
def Schedule.withPolygonFloor (s : Schedule) (N : ℕ) : Schedule where
  __ := s
  floor := max N s.floor
  χ := dyadicGate (max N s.floor)
  lowχ := dyadicLowGate (max N s.floor)
  support := dyadicGate_support _
  unit := dyadicGate_unit _
  inactive := dyadicGate_inactive _

/-- One fixed floor serves the selected heights, depth and rounded mesh at every
live polygon. No system, shape patch, incident, or frame enters its selection. -/
theorem exists_installedDyadicPolygonFloor :
    ∃ N : ℕ, ∀ {A : ScheduleInputs} (S : StageSchedule A)
      (p : ℕ → ℕ) (hStart : ∀ n, S.start n = r (p n))
      (hGap : ∀ n, p n + 12 ≤ p (n + 1)) (s : Schedule)
      (_hThreshold : Monotone s.Λ) (width : ℕ) (_hw : 0 < width),
      let σ := S.installedDyadicClockSchedule (Schedule.withPolygonFloor s N)
        (S.dyadicDepth_spacing p hStart hGap).1
      σ.floor = max N s.floor ∧ S.dyadicDepth = σ.m ∧ σ.Λ = s.Λ ∧ σ.band = s.band ∧
        mesh σ ∧ Nonempty (ScheduleBounds σ) ∧
        ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
          {J : ℝ} {barrier : Barrier} {B : QG.Canonical.BH.System w f J barrier},
          B.clock.s = σ → ∀ l : QG.Canonical.BH.IdleLaw.Live B,
          QG.Scalar.Microscopic.PhysicalPolygonRows.Windows l.val ∧ QG.Scalar.Microscopic.PackedRadialBins.Margin l.val ∧ 100 ≤ l.val.1 := by
  obtain ⟨N, hN⟩ := QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor
  refine ⟨N, ?_⟩
  intro A S p hStart hGap s hThreshold width hw σ
  obtain ⟨hMesh, hBounds⟩ := S.installedDyadicClockSchedule_spec p hStart hGap
    (Schedule.withPolygonFloor s N) hThreshold width hw
  refine ⟨rfl, rfl, rfl, rfl, hMesh, hBounds, ?_⟩
  intro c x w f J barrier B hB l
  apply QG.Scalar.Microscopic.PhysicalLiveCarrier.live_margins hN _ l
  rw [hB]
  exact le_max_left _ _

end QG.Scalar.Integration
