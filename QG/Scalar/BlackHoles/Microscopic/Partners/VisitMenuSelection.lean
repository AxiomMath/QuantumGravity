import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryMixerSelection

/-! A strict common finite menu suitable for the stationary escape selection. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open scoped Classical Topology ENNReal

namespace QG.Scalar.Microscopic

variable {Level : Type*} {dimension : Level → ℕ}
variable {frame : Measure ScalarModel.Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → ScalarModel.Hilbert}

/-- The actual dyadic test indices, with strict scalar and whole-clock
inequalities in the same product of right mixers. -/
def strictVisitMenu (P : RecordTape.Tape) (G : QG.Scalar.Evaporation.Grid)
    (error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → MixerTuple dimension → ℝ)
    (tolerance : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (clock : QG.Scalar.Evaporation.GridPoint P G → QG.Scalar.Evaporation.ClockTests (MixerTuple dimension) frame fibre)
    (clockTolerance : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ) : Set (MixerTuple dimension) :=
  {U | (∀ j p, error j p U < tolerance j p) ∧
       (∀ j p, (clock p).loss j U < (clockTolerance j p) ^ 2)}

theorem strictVisitMenu_open (P : RecordTape.Tape) (G : QG.Scalar.Evaporation.Grid)
    (error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → MixerTuple dimension → ℝ)
    (tolerance : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (clock : QG.Scalar.Evaporation.GridPoint P G → QG.Scalar.Evaporation.ClockTests (MixerTuple dimension) frame fibre)
    (clockTolerance : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (herror : ∀ j p, Continuous (error j p)) (hclock : ∀ j p, Continuous ((clock p).loss j)) :
    IsOpen (strictVisitMenu P G error tolerance clock clockTolerance) := by
  have hEq : strictVisitMenu P G error tolerance clock clockTolerance =
      (⋂ j, ⋂ p, {U | error j p U < tolerance j p}) ∩
      (⋂ j, ⋂ p, {U | (clock p).loss j U < (clockTolerance j p) ^ 2}) := by
    ext U
    simp [strictVisitMenu]
  rw [hEq]
  exact (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun p =>
    isOpen_lt (herror j p) continuous_const).inter
    (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun p =>
      isOpen_lt (hclock j p) continuous_const)

variable [Fintype Level]

/-- Use the finite product-Haar budgets at internal tolerances with strict slack. The same
draw passes every outer strict test, including the seven squared whole-clock tests. -/
theorem strictVisitMenu_nonempty (P : RecordTape.Tape) (G : QG.Scalar.Evaporation.Grid)
    (error : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → MixerTuple dimension → ℝ)
    (scalarInner scalarOuter : QG.Scalar.Evaporation.TestKind → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (herror : ∀ j p, Measurable (error j p))
    (clock : QG.Scalar.Evaporation.GridPoint P G → QG.Scalar.Evaporation.ClockTests (MixerTuple dimension) frame fibre)
    (clockInner clockOuter : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ)
    (hscalarSlack : ∀ j p, scalarInner j p < scalarOuter j p)
    (hclockSlack : ∀ j p, clockInner j p < clockOuter j p)
    (r : ℝ≥0∞) (hr : 2 ≤ r) (hr' : r ≠ ∞) (b k : ℕ)
    (hmesh : ∀ w ∈ G.widths P, (w : ℝ≥0∞) ≤ r ^ b)
    (hscalar : ∀ j p, mixerTupleHaar dimension {U | scalarInner j p < error j p U} ≤
      QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k)
    (hclockPos : ∀ j p, 0 < clockInner j p)
    (hclock : ∀ j p,
      (∫⁻ U, ENNReal.ofReal ((clock p).loss j U) ∂mixerTupleHaar dimension) ≤
        ENNReal.ofReal ((clockInner j p) ^ 2) *
          QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k) :
    (strictVisitMenu P G error scalarOuter clock clockOuter).Nonempty := by
  let M := QG.Scalar.Evaporation.testMenu P G error scalarInner herror clock clockInner
  obtain ⟨U, hU⟩ := (mixerTestMenu_dyad_good P G error scalarInner herror clock clockInner
    r hr hr' b k hmesh hscalar hclockPos hclock).2
  have h := (QG.Scalar.Evaporation.FiniteMenu.mem_good M U).mp hU
  refine ⟨U, ?_, ?_⟩
  · intro j p
    exact (not_lt.mp (h ⟨Sum.inl j, p⟩)).trans_lt (hscalarSlack j p)
  · intro j p
    exact (not_lt.mp (h ⟨Sum.inr j, p⟩)).trans_lt
      (pow_lt_pow_left₀ (hclockSlack j p) (hclockPos j p).le (by decide : 2 ≠ 0))

end QG.Scalar.Microscopic
