import QG.Canonical.BlackHoles.Composite

/-! Volumes I and V · Finite-rank physical calibration with a common fitted reference. -/

noncomputable section

namespace QG.Canonical.BH.Calibration

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Composite

variable {c : Constants} {x : Realized c} {P : ScalarModel.BH.Shape} {δ J : ℝ}
  {g : ScalarModel.BH.Geometry P δ} {w : ScalarModel.Field x} {A : Continuation g J}
  {a : ℝ} {p : Prior} {n k : ℕ}

/-- The scaled first variation of the measured mean at the given reference. -/
def meanDeviation (μ : Laws) (R : ℝ) (y f : Amp) : ℝ :=
  R * (mean μ f - R * ell units f y)

def meanChangeAt (D : Control p w A a n) (R t : ℝ) (y f : Amp) : ℝ :=
  meanDeviation (controlLaw D R t) R y f

/-- Bound the actual chosen control and fresh trial at the same reference. -/
def Absolute (D : Control p w A a n) (R t : ℝ) (y f : Amp) (ε : ℝ) : Prop :=
  |meanChangeAt D R t y f| ≤ R^ε ∧
    |meanDeviation (incoming w A a R t) R y f| ≤ R^ε

def backgroundAt (y : Amp) (f : Fin k → Amp) : Data k :=
  fun i => ell units (f i) y

/-- The trial is evaluated on its measured mean. The trial Hessian is
evaluated at the chosen reference. -/
def rawAt (y : Amp) (R : ℝ) (f : Fin k → Amp) (U : Data k → ℝ) (μ ν : Laws) : ℝ :=
  U (fun i => mean μ (f i) / R) + curvature (backgroundAt y f) U f μ ν / R^2

def correctionAt (D : Control p w A a n) (R t : ℝ) (y : Amp)
    (f : Fin k → Amp) (U : Data k → ℝ) : ℝ :=
  let z := backgroundAt y f
  fderiv ℝ U z (fun i => meanChangeAt D R t y (f i)) +
    curvature z U f (controlLaw D R t) (column w a R t x.o)

def compositeAt (D : Control p w A a n) (R t : ℝ) (y : Amp)
    (f : Fin k → Amp) (U : Data k → ℝ) (μ : Laws) : ℝ :=
  rawAt y R f U μ (column w a R t x.o) - correctionAt D R t y f U / R^2

def readingAt (l : Ladder) (T : ∀ n, Control p w A a n) (R t : ℝ) (y : Amp)
    (f : Fin k → Amp) (U : Data k → ℝ) : ℝ :=
  compositeAt (T (l.index R)) R t y f U (incoming w A a R t)

theorem meanChangeAt_continuation (D : Control p w A a n) (R t : ℝ) (f : Amp) :
    meanChangeAt D R t (A.y t) f = meanChange D R t f := rfl

theorem compositeAt_continuation (D : Control p w A a n) (R t : ℝ)
    (f : Fin k → Amp) (U : Data k → ℝ) (μ : Laws) :
    compositeAt D R t (A.y t) f U μ = composite D R t f U μ := rfl

theorem readingAt_continuation (l : Ladder) (T : ∀ n, Control p w A a n) (R t : ℝ)
    (f : Fin k → Amp) (U : Data k → ℝ) :
    readingAt l T R t (A.y t) f U = reading l T R t f U := rfl

end QG.Canonical.BH.Calibration
