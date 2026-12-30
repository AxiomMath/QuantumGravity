import QG.Scalar.Measurements.Laboratory.ElementaryPlan
import QG.Scalar.Measurements.Laboratory.LabelCells

/-! Choose the common tail for the physical exchange. A finite upper
mesh cover is used separately at each announced dyad. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.RadialDelay
open private carrier_atTop from QG.Scalar.Laboratory.Controls.HighPackets

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

structure Bins (M : UpperMesh) (j : ℕ) where
  cells : Finset ℕ
  cover : ∀ e ∈ Icc (baseMass j - 1) (baseMass j + 1), ∃ l ∈ cells, e ∈ M.cell l
  narrow : ∀ l ∈ cells, M.edge (l+1) - M.edge l ≤ Real.exp (-physicalS j) / 4
  within : ∀ l ∈ cells, M.cell l ⊆ Icc (baseMass j - 2) (baseMass j + 2)

namespace Bins

variable {M : UpperMesh} {j : ℕ} (s : Bins M j)

theorem lower {l : ℕ} (hl : l ∈ s.cells) : baseMass j - 2 ≤ M.edge l :=
  (s.within l hl (show M.edge l ∈ M.cell l from ⟨le_rfl,M.ordered (Nat.lt_succ_self _)⟩)).1

theorem high {l : ℕ} (hl : l ∈ s.cells) : 20 ≤ M.edge l := by
  have h := s.lower hl
  unfold baseMass at h
  linarith only [h, QG.Scalar.Laboratory.one_le_carrier j]

/-- Any required floor on the scalar vacancy strips is eventually met
by every bin, with no dependence on the registration. -/
theorem eventually_high (M : UpperMesh) (n : ℕ) :
    ∀ᶠ j in atTop, ∀ s : Bins M j, ∀ l ∈ s.cells, n ≤ ⌊M.edge l⌋₊ := by
  filter_upwards [carrier_atTop.eventually_ge_atTop (n+2 : ℝ)] with j hj s l hl
  apply Nat.le_floor
  have h := s.lower hl
  unfold baseMass at h
  linarith only [h, hj, QG.Scalar.Laboratory.one_le_carrier j]

theorem available (M : UpperMesh) :
    ∃ n : ℕ, ∀ j ≥ n, Nonempty (Bins M j) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (eventually_labelCells M)
  refine ⟨n,fun j hj => ?_⟩
  obtain ⟨s,hc,hw,hb⟩ := hn j hj
  exact ⟨⟨s,hc,hw,hb⟩⟩

end Bins

def PlanData.postpone {c : Constants} {x : Realized c} {w : Field x}
    {test : (∀ k, StageDesign w k) → (∀ k, Budget k) → Calendar → ℕ → Prop}
    (Y : PlanData w test) (N : ℕ) : PlanData w test :=
  { Y with start := max Y.start N
           separated := Y.separated.trans (le_max_left _ _)
           ready := fun j hj => Y.ready j ((le_max_left _ _).trans hj) }

namespace ElementaryPlan

/-- The calendar and ordinary installation survive this increase
in the first active dyad. The choice precedes all unitary inserts. -/
def onMesh (c : Constants) (P Q : ℕ → JointPrice) (M : UpperMesh) : ElementaryPlan c P Q :=
  (elementaryPlan c P Q).postpone (Bins.available M).choose

def bins (c : Constants) (P Q : ℕ → JointPrice) (M : UpperMesh)
    (j : ℕ) (hj : (onMesh c P Q M).start ≤ j) : Bins M j :=
  Classical.choice ((Bins.available M).choose_spec j ((le_max_right _ _).trans hj))

end ElementaryPlan
end QG.Scalar.Measurements.Laboratory
