import QG.Scalar.Integration.ClockLines.RegisteredLineHalfActions
import QG.Scalar.Integration.ClockLines.RegisteredLineMaskEvents
import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairedEvents
import QG.Scalar.Integration.ClockLines.RegisteredLinePositiveMotion

/-! Install the original key and age on the very coefficient used
for the occupied analysis. This precedes the choice of polygon slots. -/

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.EmissionCovariance (Data)
open Canonical.ReleasedColumn (completedMomentum)
open QG.Scalar.Microscopic.ClockAnalysisDilation (ClockLabel)
open QG.Scalar.Microscopic.OpeningInactiveStore (inactiveLabel)
open QG.Scalar.Microscopic.PhysicalClockResolution (AngularActions)
open RegisteredEmission (paired)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {Z : RegisteredClockBlocks} {c : Constants}
    {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    {P : LineFlights (elementaryInputs c).witness Z.s}
    (A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j)
    (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)
    (V : FactorMap (elementaryBoundary c))

local notation "X" => (elementaryInputs c).witness
local notation "read" => fun j hj => (A j hj).positiveRead g hg b V

/-- Use a single inactive label on the unused space. A rectangle at
any physical mass avoids it, including for labels on the same dyad. -/
structure LineResolution where
  σ : ℕ → Spectral completedHilbert ClockLabel
  events : ∀ j U, MeasurableSet U → Data (x := (elementaryInputs c).witness) ((σ j).P U)
  cuts : ∀ j U, MeasurableSet U → Commute (Z.half V.map true j) ((σ j).P U)
  labels : ∀ j v, ∀ᵐ y ∂(σ j).law v, y.1.1 = j
  native : ∀ j hj U (hU : MeasurableSet U),
    let E := lineMaskEvent ((A j hj).positiveRead g hg b V)
    (σ j).P U = paired (elementaryInputs c).witness (E U hU) +
      if inactiveLabel j ∈ U then 1 - paired (elementaryInputs c).witness (E univ MeasurableSet.univ)
      else 0
  positive : ∀ j hj U (hU : MeasurableSet U), inactiveLabel j ∉ U →
    (σ j).P U * Z.half V.map true j = lineMaskEvent ((A j hj).positiveRead g hg b V) U hU
  reversal : MeasurePreserving Front.reverse μ μ
  full : ∀ j hj, Set.range ((A j hj).data g hg b).coefficient =
    {v | completedMomentum (x := X) μ j v}
  shift : ∀ j hj, (A j hj).PureTranslation

/-- The unreduced positive cut and the reflected cut are both read
in the same finite label law. No choice of copies or grid enters. -/
def lineResolution (hrev : MeasurePreserving Front.reverse μ μ)
    (full : ∀ j hj, Set.range ((A j hj).data g hg b).coefficient =
      {v | completedMomentum (x := X) μ j v})
    (shift : ∀ j hj, (A j hj).PureTranslation) :
    LineResolution A g hg b V := by
  let E (j : ℕ) (U : Set ClockLabel) (hU : MeasurableSet U) : Op completedHilbert :=
    if hj : Z.s.floor ≤ j then lineMaskEvent (read j hj) U hU else 0
  have raw (j : ℕ) :
      ∃ R : Spectral completedHilbert ClockLabel,
        (∀ U (hU : MeasurableSet U), R.P U = paired X (E j U hU) +
          if inactiveLabel j ∈ U then 1 - paired X (E j univ MeasurableSet.univ) else 0) ∧
        (∀ U (hU : MeasurableSet U), inactiveLabel j ∉ U →
          R.P U * Z.half V.map true j = E j U hU) ∧
        (∀ U, MeasurableSet U → Commute (Z.half V.map true j) (R.P U)) ∧
        (∀ U, MeasurableSet U → Data (x := X) (R.P U)) ∧
        ∀ v, ∀ᵐ y ∂(R.law v), y.1.1 = j := by
    by_cases hj : Z.s.floor ≤ j
    · have he : E j = lineMaskEvent (read j hj) :=
        funext fun _ => funext fun _ => dite_eq_left hj
      rw [he]
      let T := A j hj
      obtain ⟨star, inter, add, off⟩ := lineMaskEvent_laws c μ j (read j hj)
        (T.positiveRead_momentum g hg b V (full j hj))
        (T.positiveRead_mask g hg b V (full j hj))
      obtain ⟨trans, sign, rot⟩ := T.positiveRead_actions g hg b V hrev (shift j hj)
      refine Z.exists_linePairedEvents V j (fun _ => T.reverse) _ star inter add ?_ off
        (lineKeyActions c μ hrev _ trans sign rot)
      intro U hU
      exact ContinuousLinearMap.ext fun v => T.positiveRead_supported g hg b V hj _
    · have he : E j = fun _ _ => (0 : Op completedHilbert) :=
        funext fun _ => funext fun _ => dite_eq_right hj
      rw [he]
      exact Z.exists_linePairedEvents V j (fun h => (hj h).elim) (fun _ _ => 0)
        (fun _ _ => by simp) (fun _ _ _ _ => (zero_mul _).symm)
        (fun _ _ _ _ => hasSum_zero) (fun _ _ => mul_zero _) rfl
        (fun _ _ => ⟨fun _ _ => Commute.zero_left _, fun _ => (map_zero _).symm,
          fun _ _ _ => (map_zero _).symm⟩)
  choose σ events positive cuts actions labels using raw
  refine ⟨σ, actions, cuts, labels, ?_, ?_, hrev, full, shift⟩
  · intro j hj U hU
    simpa only [E, dite_eq_left hj] using events j U hU
  · intro j hj U hU hu
    exact (positive j U hU hu).trans (dite_eq_left hj)

end QG.Scalar.Integration.RegisteredClockBlocks
