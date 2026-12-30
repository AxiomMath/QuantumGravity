import QG.Canonical.BlackHoles.ClockChart
import QG.Canonical.BlackHoles.IncidentCalibration

/-! The reached pressure experiment uses the actual positive late inverse of the returned
field on every input. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology Classical

namespace QG.Canonical.ReachedInverse

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open IncidentCalibration TerminalDecoder

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
    {i l : Bool} {R ε : ℝ}

/-- The positive late cut in the clock position before changing variables
to the physical time coordinate. -/
def lateBlock (B : QG.Canonical.BH.System w f J F) (j : ℕ) (v : x.H.E) :
    (B.clock.H j).E :=
  (B.clock.join j).right.pull (B.clock.line.X.P (Set.Ioi (3 * Δ B.clock.s j)))
    (BH.blockVector B.clock j v)

/-- The complement remains in its original ordinary modes. -/
def latePart (B : QG.Canonical.BH.System w f J F) (R : ℝ) (v : x.H.E) : x.H.E :=
  ∑' j, if active R j ∧ B.clock.s.floor ≤ j then
    (f.regular.trans f.particle) (B.clock.put j (lateBlock B j v))
  else 0

/-- Read the physical coefficient before the vacancy and event tests.
The clock speed enters through the completed chart and the late cut. -/
def coefficient (a : QG.Canonical.BH.Inputs B) (R : ℝ) (original : Bool)
    (v : x.H.E) (p : ReleasedColumn.ReleaseIndex) : x.H.E :=
  let j := p.1.1.1
  if hj : B.clock.s.floor ≤ j then
    if active R j ∧ p.2.1 ∈ aboveDelay B.clock.s j then
      let b := BH.blockVector B.clock j v
      (a.released.completed j hj).positive true
        (if original then ClockEntry.originalJoined B.clock j b else b) p
    else 0
  else 0

/-- The ordered and auxiliary tests use the same reached inverse. Its
coordinates include the ambient label product and both failure components. -/
structure Applied (S : IncidentCalibration.OnInputs a)
    (I : QG.Canonical.BH.IdleLaw.Inverse B a i l R ε) where
  read : I.H.E →L[ℂ] Lp x.H.E 2 (sectionMeasure a R)
  unused : ∀ j (hj : B.clock.s.floor ≤ j), Between I.H (a.released.completed j hj).unused
  outside : Between I.H x.H
  norm : ∀ y, ‖y‖ ^ 2 = ‖read y‖ ^ 2 +
    (∑' j, if hj : B.clock.s.floor ≤ j then ‖unused j hj y‖ ^ 2 else 0) + ‖outside y‖ ^ 2
  originalApply : ∀ v,
    I.P (I.U v) = I.U (ordinary x
      ((f.regular.trans f.particle) (QG.Canonical.BH.IdleLaw.activeClock B R (x.J v))))
  originalRead : ∀ v, read (I.P (I.U v)) =ᵐ[sectionMeasure a R] fun p =>
    if active R p.1.1.1 then
      (S.chart R (Body.mark l * R^3)).pre
        (S.terminal.decode R (Body.mark l * R^3) (x.J v)) p
    else 0
  completeRead : ∀ v, read (I.U v) =ᵐ[sectionMeasure a R] coefficient a R false (x.J v)
  unusedRead : ∀ v j (hj : B.clock.s.floor ≤ j),
    unused j hj (I.U v) =
      if active R j then (a.released.completed j hj).store (lateBlock B j (x.J v)) else 0
  outsideRead : ∀ v, outside (I.U v) = v - ordinary x (latePart B R (x.J v))
  vacancy : ∀ y, read (I.Q y) =ᵐ[sectionMeasure a R] fun p =>
    if (labelAt (Body.mark l * R^3) p).2.2.2.2.2.1 then
      classified a true true (read y p)
    else 0
  labels : ∀ D, MeasurableSet D → ∀ y, read (I.G.P D y) =ᵐ[sectionMeasure a R] fun p =>
    fibreTest a (labelAt (Body.mark l * R^3) p) D (read y p)
  rejected : ∀ y, (∀ j (hj : B.clock.s.floor ≤ j), unused j hj (I.G.P I.event y) = 0) ∧
    outside (I.G.P I.event y) = 0

variable {S : IncidentCalibration.OnInputs a} {I : QG.Canonical.BH.IdleLaw.Inverse B a i l R ε}

theorem Applied.originalCoefficient (A : Applied S I) (v : x.H.E) :
    A.read (I.P (I.U v)) =ᵐ[sectionMeasure a R] coefficient a R true (x.J v) := by
  filter_upwards [A.originalRead v,
    (S.chart R (Body.mark l * R^3)).resolution (x.J v)] with p h hres
  rw [h, hres]
  by_cases hfloor : B.clock.s.floor ≤ p.1.1.1 <;>
    by_cases hactive : active R p.1.1.1 <;>
    by_cases hlate : p.2.1 ∈ aboveDelay B.clock.s p.1.1.1 <;>
    simp [coefficient, hfloor, hactive, hlate]

/-- Read the successful event in the ambient coordinates, including the
test in the centre variable. The result can have broader momentum support. -/
theorem Applied.successRead (A : Applied S I) (y : I.H.E) :
    A.read (I.G.P I.event (I.Q y)) =ᵐ[sectionMeasure a R] fun p =>
      let label := labelAt (Body.mark l * R^3) p
      if label.2.2.2.2.2.1 then
        fibreTest a label I.event (classified a true true (A.read y p))
      else 0 := by
  filter_upwards [A.labels I.event I.successful.1 (I.Q y), A.vacancy y] with p h hq
  rw [h, hq]
  by_cases hlive : (labelAt (Body.mark l * R^3) p).2.2.2.2.2.1 = true <;> simp [hlive]

theorem Applied.successNorm (A : Applied S I) (y : I.H.E) :
    ‖I.G.P I.event (I.Q y)‖ ^ 2 = ‖A.read (I.G.P I.event (I.Q y))‖ ^ 2 := by
  have h := A.rejected (I.Q y)
  rw [A.norm]
  simp [h.1, h.2]

theorem Applied.priorCoefficient (A : Applied S I) (v : x.H.E) :
    A.read (I.prior v) =ᵐ[sectionMeasure a R] coefficient a R false (f.stopped v) := by
  rw [I.comparison]
  simpa only [ordinary, LinearIsometryEquiv.apply_symm_apply] using
    A.completeRead (ordinary x (f.stopped v))

def pressure (S : IncidentCalibration.OnInputs a) : Prop :=
  ∀ i l, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ R in atTop,
    (∃ I : QG.Canonical.BH.IdleLaw.Inverse B a i l R ε, Nonempty (Applied S I)) ∧
      ∃ P, QG.Canonical.BH.Body.pressureEffect B i l R ε P ∧
        1-ε ≤ (ev (QG.Canonical.BH.actual B.pair w i R (Body.mark l * R^3)) P).re

theorem pressure.original {S : IncidentCalibration.OnInputs a} (h : pressure S) :
    QG.Canonical.BH.IdleLaw.pressure B a := by
  intro i l
  filter_upwards [h i l] with ε hε
  filter_upwards [hε] with R hR
  obtain ⟨⟨I, _⟩, hP⟩ := hR
  exact ⟨⟨I⟩, hP⟩

/-- The same return chart serves the occupied columns and the reached
pressure experiment. -/
def pressureWithOccupation (A : QG.Canonical.BH.Occupation B) : Prop :=
  ∃ S : IncidentCalibration.OnInputs a, pressure S ∧
    ∀ i (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Set.Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        (S.chart R t).recovers (lt_of_lt_of_le (zero_lt_one.trans A.floor) h)
          ((A.cols i R h).atTime t u) m

end QG.Canonical.ReachedInverse
