import QG.Scalar.Laboratory.Communication.Probes.SplitValues
import QG.Scalar.Laboratory.Communication.Probes.ProbeGram

/-! The ordered field product after removing its ordinary
part and the vacuum contribution. Both orientations use the
same Stone vectors in the original shear coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert}

open ProbeTerm

def probe (c : Constants) (z : Label) : ProbeTerm :=
  ordinary (amplitude c.hbar z) (amplitude_valid c.quantum z)

def probeForm (A : Shear c) (z : Label) : WickForm :=
  A.form (shift (amplitude c.hbar z))

def ordered (A : Shear c) (f g : Amp) (z w : Label) : ℂ :=
  let X := wick (probeForm A z)
  let Y := wick (probeForm A w)
  (1 / (c.hbar : ℂ))^2 * X.symbol Y f g -
    (1 / (c.hbar : ℂ)) * ((probe c z).symbol Y f g + X.symbol (probe c w) f g)

def symmetric (A : Shear c) (f g : Amp) (z w : Label) : ℂ :=
  (1/2 : ℂ) * (ordered A f g z w + ordered A f g w z)

namespace SplitValues

variable {A : Shear c} {S : Sectors H} {B : WhiteBasis} {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g)
    (U : SplitValues A S B (S.expVec f)) (V : SplitValues A S B (S.expVec g))
    (O : SplitValues A S B S.vac)

include hf hg

theorem sub_ordered (z w : Label) :
    U.correction V z w - O.correction O z w * Complex.exp (pairAmp f g) =
      ordered A f g z w * Complex.exp (pairAmp f g) := by
  let X := ProbeTerm.wick (probeForm A z)
  let Y := ProbeTerm.wick (probeForm A w)
  have hQQ := X.sub_vacuum Y A S B (Or.inl (wick_zero _)) hf hg
    (U.quadratic z) (V.quadratic w) (O.quadratic z) (O.quadratic w)
  have hLQ := (probe c z).sub_vacuum Y A S B (Or.inr (wick_zero _)) hf hg
    (U.ordinary z) (V.quadratic w) (O.ordinary z) (O.quadratic w)
  have hQL := X.sub_vacuum (probe c w) A S B (Or.inl (wick_zero _)) hf hg
    (U.quadratic z) (V.ordinary w) (O.quadratic z) (O.ordinary w)
  unfold correction ordered
  dsimp only [X, Y] at hQQ hLQ hQL
  linear_combination (1 / (c.hbar : ℂ))^2 * hQQ -
    (1 / (c.hbar : ℂ)) * hLQ - (1 / (c.hbar : ℂ)) * hQL

theorem residual_eq (z w : Label) :
    U.residual V O (Complex.exp (pairAmp f g)) z w =
      symmetric A f g z w * Complex.exp (pairAmp f g) := by
  rw [residual, U.sub_ordered hf hg V O, U.sub_ordered hf hg V O, symmetric, ← add_mul, ← mul_assoc]

end SplitValues

end QG.Scalar.Measurements.Laboratory
