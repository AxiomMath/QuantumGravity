import QG.Scalar.Integration.Placement.RegisteredLateGrowth
import QG.Scalar.Integration.Placement.RegisteredRadialGraph

/-! From the late spectral bounds to both maximal graph estimates on each registered cut.
The radial estimate comes from the selected product. The principal particle unitary cancels
in both directions. -/

noncomputable section

open Set
namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation QG.Spectral
open private powerOrder_trans physicalInverseOrder from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace CutGrowth

variable {H : Hilbert} {A : Spectrum H} {U : Unitary H H} {q : ℝ}

theorem same (h : CutGrowth A (unitaryOp U) 1) (hA : A.nonnegative) (hq : 0 ≤ q) :
    PowerOrderOn A U univ q q := by
  have hp := h.power hA zero_lt_one hq
  rw [one_mul] at hp
  exact hp

theorem raised (h : CutGrowth A (unitaryOp U) (5/3)) (hA : A.nonnegative) (hq : 0 ≤ q) :
    PowerOrderOn A U univ (lateInverseOrder q) q := by
  have hp := h.power hA (by norm_num) hq
  rw [show 5 / 3 * q = lateInverseOrder q by unfold lateInverseOrder; ring] at hp
  exact hp

end CutGrowth

namespace RegisteredLateGrowth

variable {c : Constants} {b : ElementaryBoundary c} {F : FactorFamily b}
    (h : RegisteredLateGrowth F) {q : ℝ}

local notation "A" => b.boundary.fock.energy

include h in
theorem relative_powers (hq : 0 ≤ q) :
    PowerOrderOn A F.relative.map univ (lateInverseOrder q) q ∧
    PowerOrderOn A F.relative.map.symm univ (lateInverseOrder q) q :=
  ⟨h.relative.raised b.free.positive hq, h.reverse.raised b.free.positive hq⟩

private theorem forward_apply (F : FactorFamily b) (v : b.H.E) :
    (principalInverse F).symm v = F.radial.map (F.regular.map (F.placement.map v)) := by
  apply (principalInverse F).injective
  rw [(principalInverse F).apply_symm_apply, principalInverse_apply, F.radial.map.symm_apply_apply,
    F.regular.map.symm_apply_apply, F.placement.map.symm_apply_apply]

private theorem principal_forward (radial : PowerOrderOn A F.radial.map univ q q)
    (regular : PowerOrderOn A F.regular.map univ q q)
    (placement : PowerOrderOn A F.placement.map univ q q) :
    PowerOrderOn A (principalInverse F).symm univ q q := by
  have he : (principalInverse F).symm =
      (F.placement.map.trans F.regular.map).trans F.radial.map :=
    LinearIsometryEquiv.ext (forward_apply F)
  rw [he]
  exact powerOrder_trans (powerOrder_trans placement regular) radial

private theorem physical_forward {H : Hilbert} {E B : Spectrum H} {S J : Unitary H H}
    (hS : Transported B E S) (h : PowerOrderOn E (J.trans S) univ q q) :
    ∃ C ≥ (0 : ℝ), ∀ v w, Graph ((E).power q) v w → B.graphBound q (J v) (C * ‖w‖) := by
  obtain ⟨C, hC, hJ⟩ := h
  exact ⟨C, hC, fun v w hw => (transportBound hS q (J v) _).mpr (hJ v (mem_univ _) w hw)⟩

variable {axes : WeightedAxes} {m k : ℕ → ℕ} {G : FactorFamily (elementaryBoundary c)}
    (g : RegisteredLateGrowth G)
    (p : CutPlan G.finalLaws axes m) (s : CutPlan G.stopLaws axes k)
    (o z : OperatingData completedHilbert)

set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
local notation "X" => finalCut G p o
local notation "Y" => stoppedCut G s z

include g

theorem forward (hq : 0 ≤ q)
    (radial : PowerOrderOn E G.radial.map univ q q)
    (regular : PowerOrderOn E G.regular.map univ q q)
    (placement : PowerOrderOn E G.placement.map univ q q) :
    (∃ C ≥ (0 : ℝ), ∀ v w, Graph ((E).power q) v w →
      (X).D.energy.graphBound q ((X).J v) (C * ‖w‖)) ∧
    (∃ C ≥ (0 : ℝ), ∀ v w, Graph ((E).power q) v w →
      (Y).D.energy.graphBound q ((Y).J v) (C * ‖w‖)) := by
  have hπ := principal_forward (F := G) radial regular placement
  have hE := (elementaryBoundary c).free.positive
  constructor
  · apply physical_forward (MapLaws.energyTransport G.maps)
    have hfull := powerOrder_trans (g.final.same hE hq) hπ
    exact hfull
  · apply physical_forward (MapLaws.energyTransport G.stopMaps)
    have hfull := powerOrder_trans (g.stopped.same hE hq) hπ
    exact hfull

theorem inverse (hq : 0 ≤ q)
    (radial : PowerOrderOn E G.radial.map.symm univ (lateInverseOrder q) (lateInverseOrder q))
    (regular : PowerOrderOn E G.regular.map.symm univ (lateInverseOrder q) (lateInverseOrder q))
    (placement : PowerOrderOn E G.placement.map.symm univ (lateInverseOrder q) (lateInverseOrder q)) :
    (∃ C ≥ (0 : ℝ), ∀ v w, Graph ((X).D.energy.power (lateInverseOrder q)) v w →
      (E).graphBound q ((X).J.symm v) (C * ‖w‖)) ∧
    (∃ C ≥ (0 : ℝ), ∀ v w, Graph ((Y).D.energy.power (lateInverseOrder q)) v w →
      (E).graphBound q ((Y).J.symm v) (C * ‖w‖)) := by
  have hπ := principalInverse_power G radial regular placement
  have hE := (elementaryBoundary c).free.positive
  constructor
  · apply physicalInverseOrder (MapLaws.energyTransport G.maps)
    have hfull := powerOrder_trans hπ (g.finalInverse.raised hE hq)
    exact hfull
  · apply physicalInverseOrder (MapLaws.energyTransport G.stopMaps)
    have hfull := powerOrder_trans hπ (g.stoppedInverse.raised hE hq)
    exact hfull

end RegisteredLateGrowth
end QG.Scalar.Integration
