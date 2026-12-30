import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterRead
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterCut
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack

/-! Travelling actions on all Bochner sections, before the moving-cell screens. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.OccupiedOuterActions

open MovingCellInternal (internal split Allowed basis)
open OccupiedOuterCut (cut InBand cut_mem cut_fix weyl_mem)
open OccupiedOuterRead (Sections)
open private left_pull_apply from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack

local notation "base" => (volume : Measure (ℝ × Space3))

def act {H : Hilbert} (N : ℕ) (T : Op H) : Sections H N →L[ℂ] Sections H N :=
  ((split H N).left.pull T).compLpL 2 base

theorem act_ae {H : Hilbert} {N : ℕ} (T : Op H) (u : Sections H N) :
    ∀ᵐ z ∂base, ∀ i, act N T u z i = T (u z i) := by
  filter_upwards [((split H N).left.pull T).coeFn_compLpL u] with z hz i
  change (act N T u) z = (split H N).left.pull T (u z) at hz
  rw [hz, left_pull_apply]

theorem act_indicator {H : Hilbert} {N : ℕ} (T : Op H) {s : Set (ℝ × Space3)}
    (hs : MeasurableSet s) (hν : volume s ≠ ∞) (t : H.E) (i : Allowed N) :
    act N T (indicatorConstLp 2 hs hν ((split H N).pair t (basis N i))) =
      indicatorConstLp 2 hs hν ((split H N).pair (T t) (basis N i)) := by
  let v := (split H N).pair t (basis N i)
  let w := (split H N).pair (T t) (basis N i)
  have hv : indicatorConstLp 2 hs hν v =ᵐ[base] s.indicator (fun _ => v) := indicatorConstLp_coeFn
  have hw : indicatorConstLp 2 hs hν w =ᵐ[base] s.indicator (fun _ => w) := indicatorConstLp_coeFn
  apply Lp.ext
  refine (((split H N).left.pull T).coeFn_compLpL (indicatorConstLp 2 hs hν v)).trans ?_
  filter_upwards [hv, hw] with z hz hz'
  change (split H N).left.pull T (indicatorConstLp 2 hs hν v z) = indicatorConstLp 2 hs hν w z
  rw [hz, hz']
  by_cases h : z ∈ s
  · rw [indicator_of_mem h, indicator_of_mem h]
    exact (split H N).first T t (basis N i)
  · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero]

theorem act_domain {H : Hilbert} {N first : ℕ} {a : Cell} (T : Op H) {u : Sections H N}
    (hu : ∀ᵐ z ∂base, ¬a.fibreDomain first z.1 z.2 → u z = 0) :
    ∀ᵐ z ∂base, ¬a.fibreDomain first z.1 z.2 → act N T u z = 0 := by
  filter_upwards [hu, ((split H N).left.pull T).coeFn_compLpL u] with z hz he h
  change (act N T u) z = (split H N).left.pull T (u z) at he
  rw [he, hz h, map_zero]

variable {c : Constants} (x : Realized c) (R : ℝ) {N : ℕ}

/-- Project to the full outer band before attaching the two fixed blocks. -/
abbrev project (N : ℕ) := act N (cut x R)

theorem project_mem (u : Sections x.H N) :
    ∀ᵐ z ∂base, ∀ i, InBand x R (project x R N u z i) := by
  filter_upwards [act_ae (cut x R) u] with z hz i
  rw [project, hz]
  exact cut_mem x R _

theorem project_fix {u : Sections x.H N}
    (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i)) : project x R N u = u := by
  apply Lp.ext
  filter_upwards [act_ae (cut x R) u, hu] with z hz hv
  exact lp.ext (funext fun i => (hz i).trans (cut_fix x R (hv i)))

theorem act_weyl {g : Amp} (hg : Amplitude g)
    (hs : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0)
    {u : Sections x.H N} (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i)) :
    ∀ᵐ z ∂base, ∀ i, InBand x R (act N (unitaryOp (x.F.D g)) u z i) := by
  filter_upwards [act_ae (unitaryOp (x.F.D g)) u, hu] with z hz hv i
  rw [hz]
  exact weyl_mem x R hg hs (hv i)

end QG.Scalar.Binding.OccupiedOuterActions
