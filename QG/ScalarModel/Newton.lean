import QG.ScalarModel.Motion
import QG.ScalarModel.Processes

/-! Volume III · Three independent determinations of G from a spectral mean and two phase
contrasts. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

variable {c : Constants} {x : Realized c}

def radialTest (p : Test) :=
  HasCompactSupport p ∧ p ≠ 0 ∧ ∀ x y, ‖x‖ = ‖y‖ → p x = p y

def momentumPulse (p : Test) : Label := (0,0,p)
def configPulse (p : Test) : Label := ((0,p),0)
def newton (p : Test) (y : Space3) := ∫ z, p z ^ 2 / (4*Real.pi*‖y-z‖)
def linkEnergy (p q : Test) := ∫ y, p y ^ 2 * newton q y
def forcePair (f : Test) (e : TT) :=
  ∫ y, ∑ i, ∑ j, e.val i j y * partialD f i y * partialD f j y

def outerBand (p q : Test) :=
  ∃ d : ℝ, tsupport p ⊆ Metric.ball 0 d ∧ ∀ x ∈ tsupport q, d < ‖x‖

def calibrationData (p q f : Test) (e : TT) :=
  radialTest p ∧ radialTest q ∧ outerBand p q ∧
    HasCompactSupport f ∧ (∀ i j, HasCompactSupport (e.val i j)) ∧ 0 < forcePair f e

variable (w : Field x)

def launch (z : Label) (L : ℝ) := w.W (L • dilate L (amplitude c.hbar z)) x.o

def phaseProbe (L t : ℝ) (z h : Label) :=
  let v := x.wait (L*t) (launch w z L)
  ev v (unitaryOp (w.W (responseProbe L (amplitude c.hbar h))))

def phaseRead (L t : ℝ) (z h : Label) :=
  c.hbar * Complex.arg (phaseProbe w L t z h)

def phaseMargin (L t : ℝ) (z h : Label) :=
  1/2 < ‖phaseProbe w L t z h‖ ∧ |Complex.arg (phaseProbe w L t z h)| < Real.pi/2

def fairSign (s : Bool) : ℝ := if s then 1 else -1

def scalarContrast (p q : Test) (a t L : ℝ) :=
  (∑ i : Bool, ∑ j : Bool,
    let z := (a*fairSign i) • momentumPulse p
    let y := (a*fairSign j) • momentumPulse q
    fairSign j * (phaseRead w L t (z+y) (momentumPulse q) -
      phaseRead w L t y (momentumPulse q))) / 4

def tensorContrast (f : Test) (e : TT) (a t L : ℝ) :=
  phaseRead w L t (a • configPulse f) ((-e,0),0)

def weighed (p : Test) (a L : ℝ) :=
  let v := launch w (a • momentumPulse p) L
  2/(7*Real.pi*linkEnergy p p) *
    (a^2*(∫ y, p y^2)/2 - rawMean x.D.energy v / L) / a^4

def timedScalar (p q : Test) (a t L : ℝ) :=
  -scalarContrast w p q a t L / (14*Real.pi*a^3*t*linkEnergy q p)

def timedTensor (f : Test) (e : TT) (a t L : ℝ) :=
  (2*tensorContrast w f e a t L/(a^2*t*forcePair f e))^2 / (32*Real.pi)

def MeasuredG (Gm : ℝ) : Prop :=
  Gm = c.G ∧ (∃ p q f e, calibrationData p q f e) ∧
  ∀ p q f e, calibrationData p q f e →
    ∃ B > (0 : ℝ), ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      let a := y.1
      let t := y.2
      ∀ᶠ L in atTop,
        (∀ i j,
          let z := (a*fairSign i) • momentumPulse p
          let z' := (a*fairSign j) • momentumPulse q
          phaseMargin w L t (z+z') (momentumPulse q) ∧ phaseMargin w L t z' (momentumPulse q)) ∧
        phaseMargin w L t (a • configPulse f) ((-e,0),0) ∧
        |weighed w p a L - Gm| ≤ B*a^2 ∧
        |timedScalar w p q a t L - Gm| + |timedTensor w f e a t L - Gm| ≤ B*(a^2+t^2) ∧
        ∀ i j, ∀ z ∈ [momentumPulse p, configPulse f, fairSign j • momentumPulse q,
            fairSign i • momentumPulse p + fairSign j • momentumPulse q],
          let v := launch w (a • z) L
          v ∈ x.D.energy.operator.domain ∧ rawMean x.D.energy v ≤ B*L*a^2

end QG.ScalarModel
