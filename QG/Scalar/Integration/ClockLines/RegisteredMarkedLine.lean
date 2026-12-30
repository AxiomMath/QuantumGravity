import QG.Scalar.Integration.Experiments.RegisteredMarkedOccupied

/-! Read the clock blocks before the final registration. The ambient
analysis uses the marked binding and the original coefficient spaces. -/

noncomputable section

open ContinuousLinearMap
open scoped BigOperators

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.OccupiedSynthesis (E)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}

section Line

variable (Z : RegisteredClockBlocks) (V : FactorMap (elementaryBoundary c))
    (T : QG.Scalar.Binding.PrivateBinding.Table S n)
    (G : ∀ a : Cell, Between (Z.H a.dyad) (E c n a))

/-- Apply the actual binding and placement before reading the
selected clock block and its raw cell coefficients. -/
def markedRead (a : Cell) : Between completedHilbert (E c n a) :=
  (G a).comp ((Z.put a.dyad).toContinuousLinearMap.adjoint.comp
    ((unitaryOp V.map).comp (unitaryOp (QG.Scalar.Binding.PrivateBinding.bind T).map)))

/-- A finite squared budget on the original block pays the same
budget for every ambient input at that dyad. -/
theorem markedRead_budget
    (hZ : ∀ (j : ℕ) (u : (Z.H j).E) (s : Finset Cell),
      ∑ a ∈ s, ‖if ha : a.dyad = j then
        G a (cast (congrArg (fun k => (Z.H k).E) ha.symm) u) else 0‖ ^ 2 ≤ ‖u‖ ^ 2) :
    ∀ (j : ℕ) (v : completedHilbert.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then Z.markedRead V T G a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  intro j v s
  let w := V.map ((QG.Scalar.Binding.PrivateBinding.bind T).map v)
  let A := (Z.put j).toContinuousLinearMap.adjoint
  let u := A w
  have he : (∑ a ∈ s, ‖if a.dyad = j then Z.markedRead V T G a v else 0‖ ^ 2) =
      ∑ a ∈ s, ‖if ha : a.dyad = j then
        G a (cast (congrArg (fun k => (Z.H k).E) ha.symm) u) else 0‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.dyad = j
    · subst j
      simp only [ite_true, dite_true, cast_eq]
      rfl
    · simp only [ite_eq_right ha, dite_eq_right ha]
  have hA : ‖A‖ ≤ 1 := by
    rw [show ‖A‖ = ‖(Z.put j).toContinuousLinearMap‖ from adjoint.norm_map _]
    exact (Z.put j).norm_toContinuousLinearMap_le
  have hu : ‖u‖ ≤ ‖v‖ := calc
    ‖u‖ ≤ ‖A‖ * ‖w‖ := A.le_opNorm w
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg w)
    _ = ‖v‖ := by
      rw [one_mul]
      exact (V.map.norm_map _).trans ((QG.Scalar.Binding.PrivateBinding.bind T).map.norm_map v)
  rw [he]
  exact (hZ j u s).trans (pow_le_pow_left₀ (norm_nonneg u) hu 2)

variable {lo hi : ℝ}
    (hZ : ∀ (j : ℕ) (u : (Z.H j).E) (s : Finset Cell),
      ∑ a ∈ s, ‖if ha : a.dyad = j then
        G a (cast (congrArg (fun k => (Z.H k).E) ha.symm) u) else 0‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hActions : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := (elementaryInputs c).witness) (n := n)
      (Z.markedRead V T G))
    (H : Z.Shell V lo hi)
    (hFixed : ∀ {v : completedHilbert.E}, QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) v →
      (QG.Scalar.Binding.OccupiedReserve.marked T).fixed.fixed v = 0)

/-- The occupied input on the marked reserve, with the block read
and the entire late head selected on the original carrier. -/
def markedFromLine : RegisteredReserveInputs (.marked T) :=
  Z.marked T V (@hFixed) (Z.markedRead V T G) (Z.markedRead_budget V T G hZ) hActions H

theorem markedFromLine_fields :
    let O := Z.markedFromLine V T G hZ hActions H (@hFixed)
    O.Q = Z.Q V.map ∧ O.analyse = Z.markedRead V T G :=
  ⟨rfl, rfl⟩

end Line

/-- On the registered clock, the raw read is precisely the coefficient
map applied to the installed binding and placement block read. -/
theorem ofClock_markedRead_apply {axes : WeightedAxes} {m : ℕ → ℕ} {J : ℝ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    (d : Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) J)
    (T : QG.Scalar.Binding.PrivateBinding.Table S n)
    (G : ∀ a : Cell, Between (d.H a.dyad) (E c n a))
    (hBind : F.binding.map = (QG.Scalar.Binding.PrivateBinding.bind T).map) (a : Cell) (v : completedHilbert.E) :
    (ofClock F p o d).markedRead F.placement T G a v =
      G a (QG.Scalar.Binding.MovingOldAnalysis.blockRead d a.dyad v) := by
  have hp : (registeredFactors F p o).placement = F.placement.map := rfl
  have hb : (registeredFactors F p o).binding = F.binding.map := rfl
  change G a ((d.put a.dyad).toContinuousLinearMap.adjoint
    (F.placement.map ((QG.Scalar.Binding.PrivateBinding.bind T).map v))) =
      G a (QG.Scalar.Binding.MovingOldAnalysis.blockRead d a.dyad v)
  unfold QG.Scalar.Binding.MovingOldAnalysis.blockRead
  rw [hp, hb, hBind]
  rfl

end QG.Scalar.Integration.RegisteredClockBlocks
