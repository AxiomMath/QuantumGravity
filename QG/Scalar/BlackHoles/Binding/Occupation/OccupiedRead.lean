import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSynthesis
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOldAnalysis
import QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection

/-! Read the actual high-clock block before the occupied cell synthesis. -/

noncomputable section

open ContinuousLinearMap MeasureTheory Set QG.ScalarModel QG.Recognition
open QG.ScalarModel.BH hiding HighClock
open QG.Canonical.BH (HighClock)
open QG.Canonical.MovingProduct
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Binding.OccupiedRead

open OccupiedSynthesis (E)
open MovingOldAnalysis (blockRead lineEvent lineProjection)
open private lineEvent_measurable lineProjection_adjoint from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOldAnalysis

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ} {n : ℕ}
    (clock : HighClock x f J) (Z : ∀ a : Cell, Between (clock.H a.dyad) (E c n a))

/-- Apply the installed binding and placement, then read the clock block
with the adjoint of its physical embedding. -/
def analysis (a : Cell) : Between x.H (E c n a) :=
  (Z a).comp ((clock.put a.dyad).toContinuousLinearMap.adjoint.comp
    ((unitaryOp f.placement).comp (unitaryOp f.binding)))

theorem analysis_apply (a : Cell) (v : x.H.E) :
    analysis clock Z a v = Z a (blockRead clock a.dyad v) :=
  rfl

private theorem blockRead_norm_le (j : ℕ) (v : x.H.E) :
    ‖blockRead clock j v‖ ≤ ‖v‖ := by
  let T := (clock.put j).toContinuousLinearMap.adjoint
  have hT : ‖T‖ ≤ 1 := by
    rw [show ‖T‖ = ‖(clock.put j).toContinuousLinearMap‖ from adjoint.norm_map _]
    exact (clock.put j).norm_toContinuousLinearMap_le
  let w := f.placement (f.binding v)
  change ‖T w‖ ≤ ‖v‖
  calc
    ‖T w‖ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg w)
    _ = ‖v‖ := by simp only [one_mul, w, LinearIsometryEquiv.norm_map]

/-- A bound on the actual clock block pays the ambient finite-cell square sum
for the same dyad and every ambient input. -/
theorem analysis_budget
    (hZ : ∀ (j : ℕ) (u : (clock.H j).E) (s : Finset Cell),
      ∑ a ∈ s, ‖if ha : a.dyad = j then
        Z a (cast (congrArg (fun k => (clock.H k).E) ha.symm) u) else 0‖ ^ 2 ≤ ‖u‖ ^ 2) :
    ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then analysis clock Z a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  intro j v s
  let u := blockRead clock j v
  have he : (∑ a ∈ s, ‖if a.dyad = j then analysis clock Z a v else 0‖ ^ 2) =
      ∑ a ∈ s, ‖if ha : a.dyad = j then
        Z a (cast (congrArg (fun k => (clock.H k).E) ha.symm) u) else 0‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.dyad = j
    · subst j
      simp [analysis_apply, u]
    · simp only [ite_eq_right ha, dite_eq_right ha]
  rw [he]
  exact (hZ j u s).trans
    (pow_le_pow_left₀ (norm_nonneg _) (blockRead_norm_le clock j v) 2)

private theorem right_pull_mul {H K L : Hilbert} (S : Split H K L) (P Q : Op K) :
    S.right.pull P * S.right.pull Q = S.right.pull (P * Q) := by
  apply onTotal (QG.Witness.pairTotal S)
  rintro ⟨u, v⟩
  simp only [mul_apply_eq_comp, S.second]

/-- The signed line restriction is an orthogonal projection on the joined block. -/
theorem lineProjection_project (a : Cell) : IsStarProjection (lineProjection clock a) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr (lineProjection_adjoint clock a)⟩
  let S := lineEvent clock a
  have hS := lineEvent_measurable clock a
  change (clock.join a.dyad).right.pull (clock.line.X.P S) *
    (clock.join a.dyad).right.pull (clock.line.X.P S) =
    (clock.join a.dyad).right.pull (clock.line.X.P S)
  rw [right_pull_mul, ← clock.line.X.inter S S hS hS, inter_self]

private theorem speed_pos (j : ℕ) : 0 < clockSpeed clock.s j := by
  unfold clockSpeed gain
  exact inv_pos.mpr (Real.rpow_pos_of_pos (by unfold r; positivity) _)

private theorem lower_pos (j : ℕ) : 0 < 4 * r j * clock.s.h j := by
  have hh : 0 < clock.s.h j := (clock.s.slow clock.s.h (by simp)).2.2 j
  have hr : 0 < r j := by unfold r; positivity
  positivity

private theorem lineEvent_sign {a : Cell} {t : ℝ} (ht : t ∈ lineEvent clock a) :
    if a.positive then 0 < t else t < 0 := by
  obtain ⟨u, hu, rfl⟩ := ht
  have hpos := mul_pos (speed_pos clock a.dyad) ((lower_pos clock a.dyad).trans hu.1)
  cases ha : a.positive
  · change (-(1 : ℝ)) * clockSpeed clock.s a.dyad * u < 0
    simpa only [neg_mul, one_mul, neg_lt_zero] using hpos
  · change 0 < (1 : ℝ) * clockSpeed clock.s a.dyad * u
    rwa [one_mul]

/-- The open cutoff starts past (4\Delta) in absolute line position, with
the original (x = \lambda u) convention and either sign. -/
theorem lineEvent_abs_gt_four {a : Cell} {t : ℝ} (ht : t ∈ lineEvent clock a) :
    4 * Δ clock.s a.dyad < |t| := by
  obtain ⟨u, hu, rfl⟩ := ht
  have hs := speed_pos clock a.dyad
  have hu₀ : 0 < u := (lower_pos clock a.dyad).trans hu.1
  have hsign : |if a.positive then (1 : ℝ) else -1| = 1 := by
    cases a.positive <;> simp
  calc
    _ = clockSpeed clock.s a.dyad * (4 * r a.dyad * clock.s.h a.dyad) := by unfold Δ; ring
    _ < clockSpeed clock.s a.dyad * u := mul_lt_mul_of_pos_left hu.1 hs
    _ = _ := by rw [abs_mul, abs_mul, hsign, abs_of_pos hs, abs_of_pos hu₀, one_mul]

private theorem lineEvent_disjoint {a z : Cell} (hs : a.positive ≠ z.positive) :
    Disjoint (lineEvent clock a) (lineEvent clock z) := by
  apply Set.disjoint_left.mpr
  intro t ht hz
  have hta := lineEvent_sign clock ht
  have htz := lineEvent_sign clock hz
  cases ha : a.positive <;> cases hb : z.positive <;> simp_all <;> linarith

/-- At a common dyad, the two opposite signed restrictions multiply to zero.
The equality of dyads transports only the ambient block type. -/
theorem lineProjection_apart {a z : Cell} (hdyad : a.dyad = z.dyad)
    (hs : a.positive ≠ z.positive) :
    lineProjection clock a *
      cast (congrArg (fun k => Op (clock.H k)) hdyad.symm) (lineProjection clock z) = 0 := by
  have hdisjoint := lineEvent_disjoint clock hs
  have hz : clock.line.X.P ∅ = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    rw [zero_apply]
    exact (lawZero clock.line.X MeasurableSet.empty u).mp measure_empty
  rcases a with ⟨j, aSign, aParity, aIndex⟩
  rcases z with ⟨k, zSign, zParity, zIndex⟩
  change j = k at hdyad
  subst k
  unfold lineProjection
  rw [cast_eq]
  rw [right_pull_mul, ← clock.line.X.inter _ _ (lineEvent_measurable clock _)
    (lineEvent_measurable clock _), disjoint_iff_inter_eq_empty.mp hdisjoint, hz, map_zero]

private theorem lineProjection_late (a : Cell) :
    lineProjection clock a *
      (clock.join a.dyad).right.pull (clock.line.X.P {t | 3 * Δ clock.s a.dyad < |t|}) =
      lineProjection clock a := by
  let S := lineEvent clock a
  let L : Set ℝ := {t | 3 * Δ clock.s a.dyad < |t|}
  have hL : MeasurableSet L := measurableSet_lt measurable_const continuous_abs.measurable
  have hsub : S ⊆ L := by
    intro t ht
    have hΔ : 0 ≤ Δ clock.s a.dyad := by
      have hs := speed_pos clock a.dyad
      have hr : 0 < r a.dyad := by unfold r; positivity
      have hh := (clock.s.slow clock.s.h (by simp)).2.2 a.dyad
      unfold Δ
      positivity
    exact (show 3 * Δ clock.s a.dyad ≤ 4 * Δ clock.s a.dyad by linarith).trans_lt
      (lineEvent_abs_gt_four clock ht)
  change (clock.join a.dyad).right.pull (clock.line.X.P S) *
    (clock.join a.dyad).right.pull (clock.line.X.P L) =
    (clock.join a.dyad).right.pull (clock.line.X.P S)
  rw [right_pull_mul, ← clock.line.X.inter S L (lineEvent_measurable clock a) hL,
    inter_eq_left.mpr hsub]

private theorem blockRead_late {j : ℕ} (hj : clock.s.floor ≤ j) (v : x.H.E) :
    blockRead clock j (QG.Scalar.Microscopic.lateProjection clock j v) =
      (clock.join j).right.pull (clock.line.X.P {t | 3 * Δ clock.s j < |t|}) (blockRead clock j v) := by
  rw [QG.Scalar.Microscopic.lateProjection_apply, QG.Canonical.LateRanges.lateBlock, ite_eq_left hj]
  unfold blockRead
  rw [f.binding.apply_symm_apply, f.placement.apply_symm_apply, adjointIso]

/-- Above the floor, the full late projection preserves every analysis
column supported in its own signed line restriction. -/
theorem analysis_late
    (hZ : ∀ (a : Cell) (u : (clock.H a.dyad).E), Z a (lineProjection clock a u) = Z a u)
    (a : Cell) (ha : clock.s.floor ≤ a.dyad) (v : x.H.E) :
    analysis clock Z a (QG.Scalar.Microscopic.lateProjection clock a.dyad v) = analysis clock Z a v := by
  rw [analysis_apply, analysis_apply, blockRead_late clock ha]
  let u := blockRead clock a.dyad v
  let L := (clock.join a.dyad).right.pull (clock.line.X.P {t | 3 * Δ clock.s a.dyad < |t|})
  calc
    Z a (L u) = Z a (lineProjection clock a (L u)) := (hZ a _).symm
    _ = Z a (lineProjection clock a u) :=
      congrArg (Z a) (DFunLike.congr_fun (lineProjection_late clock a) u)
    _ = Z a u := hZ a u

/-- Below the active floor the full late projection, hence its analysis, vanishes. -/
theorem analysis_late_below (a : Cell) (ha : a.dyad < clock.s.floor) (v : x.H.E) :
    analysis clock Z a (QG.Scalar.Microscopic.lateProjection clock a.dyad v) = 0 := by
  rw [QG.Scalar.Microscopic.lateProjection_apply, QG.Canonical.LateRanges.lateBlock,
    ite_eq_right (not_le_of_gt ha), map_zero]

end QG.Scalar.Binding.OccupiedRead
