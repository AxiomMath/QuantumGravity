import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserveProduct
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOldAnalysis

/-! The old occupied analysis in the installed product coordinates and the
exact trim at the past endpoint of each signed clock line. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open QG.ScalarModel.BH hiding HighClock
open QG.Canonical.BH (HighClock)
open QG.Canonical.MovingProduct QG.Recognition QG.Witness
open scoped Classical

namespace QG.Scalar.Binding.OccupiedLine

open MovingOldAnalysis

open private lineEvent_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOldAnalysis

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
variable {b : Radius} {p : Body.Calibration b}

private theorem lineEvent_inter_past (clock : HighClock x f J) (a : Cell) :
    lineEvent clock a ∩ {z : ℝ | clockSpeed clock.s a.dyad * (r a.dyad) ^ 4 ≤ |z|} = ∅ := by
  have hR : 0 < r a.dyad := by unfold r; positivity
  have hh := (clock.s.slow clock.s.h (by simp)).2.2 a.dyad
  have hspeed : 0 < clockSpeed clock.s a.dyad := by
    unfold clockSpeed gain
    exact inv_pos.mpr (Real.rpow_pos_of_pos hR _)
  have hsign : |if a.positive then (1 : ℝ) else -1| = 1 := by
    cases a.positive <;> norm_num
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨⟨u, hu, rfl⟩, hpast⟩
  have hu0 : 0 ≤ u := (show 0 ≤ 4 * r a.dyad * clock.s.h a.dyad by positivity).trans hu.1.le
  change clockSpeed clock.s a.dyad * (r a.dyad) ^ 4 ≤
    |(if a.positive then (1 : ℝ) else -1) * clockSpeed clock.s a.dyad * u| at hpast
  rw [abs_mul, abs_mul, hsign, abs_of_pos hspeed, abs_of_nonneg hu0, one_mul] at hpast
  exact (mul_lt_mul_of_pos_left hu.2 hspeed).not_ge hpast

private theorem lineProjection_past (clock : HighClock x f J) (a : Cell) :
    lineProjection clock a *
      (clock.join a.dyad).right.pull
        (clock.line.X.P {z : ℝ | clockSpeed clock.s a.dyad * (r a.dyad) ^ 4 ≤ |z|}) = 0 := by
  let S := clock.join a.dyad
  let I := lineEvent clock a
  let P : Set ℝ := {z | clockSpeed clock.s a.dyad * (r a.dyad) ^ 4 ≤ |z|}
  let X := clock.line.X
  have hzero : X.P I * X.P P = 0 := by
    have hP : MeasurableSet P := measurableSet_le measurable_const measurable_id.abs
    rw [← X.inter I P (lineEvent_measurable clock a) hP, show I ∩ P = ∅ from
      lineEvent_inter_past clock a]
    ext v
    exact (lawZero X MeasurableSet.empty v).mp measure_empty
  have hmul : S.right.pull (X.P I * X.P P) = S.right.pull (X.P I) * S.right.pull (X.P P) := by
    apply onTotal (pairTotal S)
    rintro ⟨v, w⟩
    simp only [mul_apply_eq_comp, S.second]
  change S.right.pull (X.P I) * S.right.pull (X.P P) = 0
  rw [← hmul, hzero, map_zero]

/-- Past the closed cutoff on either sign, every old coefficient on the
open contraction interval is zero. This supplies `Placement.oldTrim`. -/
theorem oldTrim {M : Body.Assignment f p} {Q : ℕ → Op x.H}
    {O : LateRanges.OldImage M Q} {A : Product M} {clock : HighClock x f J}
    (L : Old O A clock) (j : ℕ) (v : x.H.E) (hv : Q j v = v)
    (ht : LateRanges.pastTrim clock j v) : M.moving (f.occupied.symm v) = 0 := by
  have hSum := L.good j v
  rw [hv] at hSum
  apply hSum.unique
  refine hasSum_zero.congr_fun ?_
  intro a
  by_cases ha : a.dyad = j
  · rw [ite_eq_left ha]
    change (A.row a).attach (L.analyse a (blockRead clock a.dyad v)) = 0
    have hfix : LateRanges.pastTrim clock a.dyad v := by rwa [ha]
    have hzero : lineProjection clock a (blockRead clock a.dyad v) = 0 := by
      calc
        _ = lineProjection clock a
            ((clock.join a.dyad).right.pull (clock.line.X.P
              {z | clockSpeed clock.s a.dyad * (r a.dyad) ^ 4 ≤ |z|})
                (blockRead clock a.dyad v)) :=
          congrArg (lineProjection clock a) hfix.symm
        _ = 0 := DFunLike.congr_fun (lineProjection_past clock a) (blockRead clock a.dyad v)
    have hread : L.analyse a (lineProjection clock a (blockRead clock a.dyad v)) =
        L.analyse a (blockRead clock a.dyad v) := L.fromLine a (blockRead clock a.dyad v)
    rw [hzero, map_zero] at hread
    rw [← hread, map_zero]
  · rw [ite_eq_right ha]

/-- Install a bounded original-line coefficient analysis in the literal
product coordinates of the fixed-compression assignment. -/
def assignedOld {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
    (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))
    {Q : ℕ → Op x.H} (O : LateRanges.OldImage (FixedCompression.assignment D.fixed K) Q)
    (clock : HighClock x f J)
    (Z : ∀ a : Cell, Between (clock.H a.dyad)
      (MovingCellCoefficients.hilbert a c (GlobalTableSpectrum.floor n) (MovingDigitSupply.digits a.scaleIndex)))
    (hLine : ∀ a v, Z a (lineProjection clock a v) = Z a v)
    (hSum : ∀ j v, HasSum (fun a : Cell => if a.dyad = j then
      D.attachment a (Z a (blockRead clock a.dyad (Q j v))) else 0)
      ((FixedCompression.assignment D.fixed K).moving (f.occupied.symm (Q j v)))) :
    Old O (OccupiedReserve.product D K hC hτ) clock := by
  let A := OccupiedReserve.product D K hC hτ
  let analyse (a : Cell) : Between (clock.H a.dyad) (A.row a).product.H :=
    (D.fromState K hC hτ a).toLinearIsometry.toContinuousLinearMap.comp (Z a)
  have hAnalyse (a : Cell) (u : (clock.H a.dyad).E) :
      analyse a u = D.fromState K hC hτ a (Z a u) := rfl
  change Old O A clock
  refine ⟨analyse, ?_, ?_⟩
  · intro a v
    change analyse a (lineProjection clock a v) = analyse a v
    rw [hAnalyse, hAnalyse, hLine]
  · intro j v
    apply (hSum j v).congr_fun
    intro a
    by_cases ha : a.dyad = j
    · simp only [ite_eq_left ha]
      exact D.attach_fromState K hC hτ a (Z a (blockRead clock a.dyad (Q j v)))
    · simp only [ite_eq_right ha]

end QG.Scalar.Binding.OccupiedLine
