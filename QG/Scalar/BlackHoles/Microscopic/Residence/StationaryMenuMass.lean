import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReadySelection

/-! Quantitative rejection on the original menu before the stationary
mixers at different keys are drawn together. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening.OriginalMenu

private theorem isOpen_all_lt {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (f : ι → X → ℝ) (w : ι → ℝ) (hf : ∀ i, Continuous (f i)) :
    IsOpen {u | ∀ i, f i u < w i} := by
  have he : {u | ∀ i, f i u < w i} = ⋂ i, {u | f i u < w i} := by
    ext u
    simp
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (hf i) continuous_const

variable {L κ η : Type*} [Fintype L] [Fintype κ] [Fintype η]
  {dim : L → ℕ} {R : ℝ} {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
  (menu : OriginalMenu dim R frame fibre κ)

/-- The outer strict event for the original menu and any further
continuous tests, including the two early Haar costs. -/
def accepts (cost : η → MixerTuple dim → ℝ) (outer : η → ℝ) : Set (MixerTuple dim) :=
  strictVisitMenu menu.tape menu.grid menu.error menu.scalarOuter menu.clock menu.clockOuter ∩
    {U | ∀ a, menu.extra a U < menu.extraOuter a} ∩ {U | ∀ j, cost j U < outer j}

theorem isOpen_accepts (cost : η → MixerTuple dim → ℝ) (outer : η → ℝ)
    (hcost : ∀ j, Continuous (cost j)) : IsOpen (menu.accepts cost outer) :=
  ((strictVisitMenu_open menu.tape menu.grid menu.error menu.scalarOuter menu.clock
    menu.clockOuter menu.continuousError menu.continuousClock).inter
      (isOpen_all_lt menu.extra menu.extraOuter menu.continuousExtra)).inter
    (isOpen_all_lt cost outer hcost)

/-- Keep the whole rejection budget so that it can be summed over the
actual settings at one dyad before imposing coupled tests. The clock
tests use their squared inner thresholds on the original Haar law. -/
theorem measure_reject_le (hR : 2 ≤ ENNReal.ofReal R)
    (cost : η → MixerTuple dim → ℝ) (inner outer : η → ℝ)
    (hcost : ∀ j, Continuous (cost j)) (hslack : ∀ j, inner j < outer j)
    (budget : η → ℝ≥0∞)
    (hbudget : ∀ j, mixerTupleHaar dim {U | inner j < cost j U} ≤ budget j) :
    mixerTupleHaar dim (menu.accepts cost outer)ᶜ ≤
      ((ENNReal.ofReal R) ^ (menu.accuracy + 2))⁻¹ + (∑ a, menu.budget a) + ∑ a, budget a := by
  let μ := mixerTupleHaar dim
  let base := QG.Scalar.Evaporation.testMenu menu.tape menu.grid menu.error menu.scalarInner
    (fun j p => (menu.continuousError j p).measurable) menu.clock menu.clockInner
  let extras := QG.Scalar.Evaporation.FiniteMenu.ofErrors menu.extra menu.extraInner
    (fun a => (menu.continuousExtra a).measurable)
  let aux := QG.Scalar.Evaporation.FiniteMenu.ofErrors cost inner (fun a => (hcost a).measurable)
  have hbase : 1 - ((ENNReal.ofReal R) ^ (menu.accuracy + 2))⁻¹ ≤ μ base.good :=
    (mixerTestMenu_dyad_good menu.tape menu.grid menu.error menu.scalarInner
      (fun j p => (menu.continuousError j p).measurable) menu.clock menu.clockInner
      (ENNReal.ofReal R) hR ENNReal.ofReal_ne_top menu.widthOrder menu.accuracy menu.mesh
      menu.scalarBudget menu.clockPos menu.clockBudget).1
  have hbase' : μ base.goodᶜ ≤ ((ENNReal.ofReal R) ^ (menu.accuracy + 2))⁻¹ := by
    rw [measure_compl base.measurable_good (measure_ne_top μ _), measure_univ]
    exact tsub_le_iff_tsub_le.mp hbase
  have hsub : (menu.accepts cost outer)ᶜ ⊆ (base.goodᶜ ∪ (⋃ a, extras.bad a)) ∪
      (⋃ a, aux.bad a) := by
    intro U hU
    by_contra h
    have hb : U ∈ base.good := by
      by_contra hn
      exact h (Or.inl (Or.inl hn))
    have hb' := (base.mem_good U).mp hb
    apply hU
    refine ⟨⟨⟨fun j p => (not_lt.mp (hb' ⟨Sum.inl j, p⟩)).trans_lt
      (menu.scalarSlack j p), fun j p => (not_lt.mp (hb' ⟨Sum.inr j, p⟩)).trans_lt
        (pow_lt_pow_left₀ (menu.clockSlack j p) (menu.clockPos j p).le (by decide : 2 ≠ 0))⟩,
      fun a => ?_⟩, fun j => ?_⟩
    · have ha : ¬ menu.extraInner a < menu.extra a U :=
        fun ha => h (Or.inl (Or.inr (mem_iUnion.mpr ⟨a, ha⟩)))
      exact (not_lt.mp ha).trans_lt (menu.extraSlack a)
    · have hj : ¬ inner j < cost j U := fun hj => h (Or.inr (mem_iUnion.mpr ⟨j, hj⟩))
      exact (not_lt.mp hj).trans_lt (hslack j)
  have hextra := (extras.measure_bad_le μ).trans (Finset.sum_le_sum fun i _ => menu.extraBudget i)
  have haux := (aux.measure_bad_le μ).trans (Finset.sum_le_sum fun i _ => hbudget i)
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hbase' hextra)) haux)

end QG.Scalar.Microscopic.PhysicalStationaryOpening.OriginalMenu
