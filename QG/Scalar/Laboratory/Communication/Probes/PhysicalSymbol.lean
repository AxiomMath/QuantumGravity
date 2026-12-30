import QG.Scalar.Laboratory.Communication.Probes.FlatPolynomial
import QG.Scalar.Laboratory.Communication.Probes.SymbolPrice
import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait

/-! A fixed-cut matrix test in the shear coordinates, with the
same rotated inputs, spatial cutoff and time offset at every degree. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open private flight_pair from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert}

/-- The time offset rotates both arguments before any contraction. -/
def sample (R : Smoothing) (A : Test → Amp → Amp → ℂ) : SplitSymbol :=
  fun n p f g => A (labSplitBump R n p.2) (freeFlight p.1 f) (freeFlight p.1 g)

def timeForm (A : Shear c) (u : Test) : WickForm :=
  probeForm A (labSplitAxes c 1 u 0)

def linearTerm (c : Constants) (R : Smoothing) (j : Index) : SplitSymbol :=
  sample R fun u => linearMean (amplitude c.hbar (labSplitAxes c 1 u j))

def quadraticTerm (A : Shear c) (R : Smoothing) : SplitSymbol :=
  sample R fun u => wickMean (timeForm A u)

def singleTerm (A : Shear c) (R : Smoothing) (j : Axis) : SplitSymbol :=
  sample R fun u => mixedContraction (timeForm A u) (amplitude c.hbar (labSplitAxes c 1 u j.succ))

def doubleTerm (A : Shear c) (R : Smoothing) : SplitSymbol :=
  sample R fun u => wickContraction (timeForm A u)

/-- A cut function of the two coherent labels, independent of the
Fock realization and of the choice of a white basis. -/
def rowSymbol (A : Shear c) (R : Smoothing) (j : Index) : SplitSymbol :=
  sample R fun u => polynomial c j (timeForm A u) (amplitude c.hbar (labSplitAxes c 1 u j))

theorem residual_symbol (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    (R : Smoothing) (j : Index) (n : ℕ) (p : ℝ × Space3)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (U : SplitValues A S B (S.expVec (freeFlight p.1 f)))
    (V : SplitValues A S B (S.expVec (freeFlight p.1 g)))
    (O : SplitValues A S B S.vac) :
    let q := labSplitAxes c 1 (labSplitBump R n p.2)
    U.residual V O (Complex.exp (pairAmp f g)) (q 0) (q j) =
      rowSymbol A R j n p f g * Complex.exp (pairAmp f g) := by
  intro q
  have hF := freeFlight_valid p.1 hf
  have hG := freeFlight_valid p.1 hg
  rw [← flight_pair p.1 f g, U.residual_eq hF hG V O,
    symmetric_axis A (labSplitBump R n p.2) j hF hG]
  rfl

end QG.Scalar.Measurements.Laboratory
