import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBudget

/-! The original joint release masks on the two raw Fourier columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.MovingProduct (Cell)
open Canonical.ReleasedColumn (JointIndex)
open QG.Scalar.Binding.OccupiedFourier (maskEvent maskEvent_measurable)
open private retain retain_coe from QG.Canonical.BlackHoles.ResidualSlots
open private maskEvent_apart from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourier
open private parityBase parity_sum_le from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBudget
open private norm_sq_eq_mass mass_ne_top from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedWindow

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Retain the release label and the original hard and stored frequency mask. -/
def lineMask {c : Constants} (x : Realized c) (μ : Measure Front.Fine) (a : Cell) :
    Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × ℝ × Space3))) →L[ℂ]
      Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × ℝ × Space3))) :=
  retain (x := x) (μ.prod (volume : Measure (ℝ × ℝ × Space3))) (maskEvent_measurable a)

private theorem lineMask_sum_le {c : Constants} (x : Realized c) (μ : Measure Front.Fine)
    (s : Finset Cell) (apart : (↑s : Set Cell).PairwiseDisjoint maskEvent)
    (u : Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × ℝ × Space3)))) :
    ∑ a ∈ s, ‖lineMask x μ a u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let ν : Measure JointIndex := μ.prod (volume : Measure (ℝ × ℝ × Space3))
  let m (a : Cell) (e : JointIndex) := ‖(maskEvent a).indicator u e‖ₑ ^ 2
  have hm (a : Cell) : Measurable (m a) :=
    ((Lp.stronglyMeasurable u).indicator (maskEvent_measurable a)).enorm.pow_const _
  have hMass (a : Cell) :
      (∫⁻ e, m a e ∂ν) = ∫⁻ e, ‖lineMask x μ a u e‖ₑ ^ 2 ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [retain_coe (x := x) (μ := ν) (maskEvent_measurable a) u] with e he
    change lineMask x μ a u e = (maskEvent a).indicator u e at he
    simp only [m, he]
  have hPoint (e : JointIndex) : ∑ a ∈ s, m a e ≤ ‖u e‖ₑ ^ 2 := by
    by_cases he : ∃ a ∈ s, e ∈ maskEvent a
    · obtain ⟨a, ha, hz⟩ := he
      rw [Finset.sum_eq_single_of_mem a ha]
      · simp only [m, indicator_of_mem hz, le_refl]
      · intro b hb hba
        have hnot : e ∉ maskEvent b := fun h => Set.disjoint_left.mp (apart hb ha hba) h hz
        simp [m, indicator_of_notMem hnot]
    · have hz (a : Cell) (ha : a ∈ s) : m a e = 0 := by
        have hnot : e ∉ maskEvent a := fun hz => he ⟨a, ha, hz⟩
        simp [m, indicator_of_notMem hnot]
      rw [Finset.sum_eq_zero hz]
      exact bot_le
  have hNorm (a : Cell) : ‖lineMask x μ a u‖ ^ 2 = (∫⁻ e, m a e ∂ν).toReal :=
    (norm_sq_eq_mass _).trans (congrArg ENNReal.toReal (hMass a).symm)
  simp only [hNorm, norm_sq_eq_mass u]
  rw [← ENNReal.toReal_sum (fun a _ => by rw [hMass]; exact mass_ne_top (lineMask x μ a u)),
    ← lintegral_finsetSum s (fun a _ => hm a)]
  exact ENNReal.toReal_mono (mass_ne_top u) (lintegral_mono hPoint)

/-- The two parity weights share one retained mask per cell and sign. -/
theorem lineMask_budget {c : Constants} (x : Realized c) (μ : Measure Front.Fine) (j : ℕ)
    (U : Bool → Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × ℝ × Space3)))) (g : Cell → ℝ)
    (hg : ∀ a : Cell, a.dyad = j →
      (g {a with parity := false}) ^ 2 + (g {a with parity := true}) ^ 2 ≤
        ‖lineMask x μ a (U a.positive)‖ ^ 2) (s : Finset Cell) :
    ∑ a ∈ s, (if a.dyad = j then (g a) ^ 2 else 0) ≤ ‖U true‖ ^ 2 + ‖U false‖ ^ 2 := by
  rw [← Finset.sum_filter]
  let t := (s.filter fun a => a.dyad = j).image parityBase
  have ht : ∀ a ∈ t, a.dyad = j ∧ a.parity = false := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨(Finset.mem_filter.mp hb).2, rfl⟩
  refine (parity_sum_le g _).trans ((Finset.sum_le_sum (fun a ha => hg a (ht a ha).1)).trans ?_)
  have hSide (side : Bool) :
      ∑ a ∈ t.filter (fun a => a.positive = side), ‖lineMask x μ a (U a.positive)‖ ^ 2 ≤
        ‖U side‖ ^ 2 := by
    calc
      _ = ∑ a ∈ t.filter (fun a => a.positive = side), ‖lineMask x μ a (U side)‖ ^ 2 :=
        Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      _ ≤ _ := lineMask_sum_le x μ _ (by
        intro a ha b hb hab
        obtain ⟨ha, hapos⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb, hbpos⟩ := Finset.mem_filter.mp hb
        exact maskEvent_apart ((ht a ha).1.trans (ht b hb).1.symm) (hapos.trans hbpos.symm)
          ((ht a ha).2.trans (ht b hb).2.symm) hab) _
  calc
    _ = ∑ side : Bool, ∑ a ∈ t.filter (fun a => a.positive = side), ‖lineMask x μ a (U a.positive)‖ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ ≤ ∑ side : Bool, ‖U side‖ ^ 2 := Finset.sum_le_sum fun side _ => hSide side
    _ = _ := by rw [Fintype.univ_bool, Finset.sum_pair (by decide)]

end QG.Scalar.Integration.RegisteredClockBlocks
