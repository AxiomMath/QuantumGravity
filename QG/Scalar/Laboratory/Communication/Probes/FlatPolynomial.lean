import QG.Scalar.Laboratory.Communication.Probes.SplitSymbol
import QG.Scalar.Laboratory.Communication.Probes.ProbeScalar
import QG.Scalar.Laboratory.Communication.Probes.ProbeCross
import QG.Scalar.Laboratory.Communication.Probes.ProbeDouble
import QG.Scalar.Laboratory.Communication.Probes.ProbeSpatial

/-! Four homogeneous terms in the flat, vacuum-subtracted Wick
correction. Symmetrization leaves one mixed pair for a spatial
axis and two for the time axis. -/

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

def linearMean (d f g : Amp) : ℂ :=
  Complex.I * (pairAmp d g - pairAmp f d)

def wickMean (P : WickForm) (f g : Amp) : ℂ :=
  quadratic_amount P ((1/2 : ℂ) • (f+g)) ((Complex.I/2) • (f-g)) Complex.I

def mixedContraction (P : WickForm) (d f g : Amp) : ℂ :=
  single P d ((1/2 : ℂ) • (f+g)) ((Complex.I/2) • (f-g)) Complex.I

def wickContraction (P : WickForm) (f g : Amp) : ℂ :=
  double P ((1/2 : ℂ) • (f+g)) ((Complex.I/2) • (f-g)) Complex.I

def polynomial (c : Constants) (j : Index) (P : WickForm) (d f g : Amp) : ℂ :=
  let h := 1 / (c.hbar : ℂ)
  let mixed := mixedContraction P d f g - linearMean d f g * wickMean P f g
  if j = 0 then h^2 * (4 * wickContraction P f g + (wickMean P f g)^2) + 2 * h * mixed
  else h * mixed

theorem sym_cross (c : Constants) (P : WickForm) (z : Label) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    let d := amplitude c.hbar z
    (probe c z).symbol (wick P) f g + (wick P).symbol (probe c z) f g =
      2 * (linearMean d f g * wickMean P f g - mixedContraction P d f g) := by
  intro d
  have hd := amplitude_valid c.quantum z
  have h := cross P hd ((1/2 : ℂ) • (f+g)) ((Complex.I/2) • (f-g)) Complex.I
  rw [ordinary_scalar hd hf hg] at h
  exact h

theorem symmetric_axis (A : Shear c) (u : Test) (j : Index) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    let q := labSplitAxes c 1 u
    symmetric A f g (q 0) (q j) =
      polynomial c j (probeForm A (q 0)) (amplitude c.hbar (q j)) f g := by
  intro q
  let P := probeForm A (q 0)
  let X := wick P
  let h := 1 / (c.hbar : ℂ)
  have hCross := sym_cross c P (q j) hf hg
  cases j using Fin.cases with
  | zero =>
    have hSquare : X.symbol X f g = 4 * wickContraction P f g + wickMean P f g ^ 2 :=
      ProbeTerm.square P _ _ _
    change (1/2 : ℂ) * (ordered A f g (q 0) (q 0) + ordered A f g (q 0) (q 0)) =
      polynomial c 0 P (amplitude c.hbar (q 0)) f g
    simp only [ordered, polynomial, ite_true]
    unfold X P at hSquare
    unfold P at hCross
    rw [hSquare, hCross]
    ring
  | succ i =>
    let Y := wick (probeForm A (q i.succ))
    have hY (Z : ProbeTerm) : Y.symbol Z f g = 0 ∧ Z.symbol Y f g = 0 :=
      spatial_vanish Z A u i _ _ _
    have hz : i.succ ≠ (0 : Index) := Fin.succ_ne_zero i
    change (1/2 : ℂ) * ((h^2 * X.symbol Y f g - h *
      ((probe c (q 0)).symbol Y f g + X.symbol (probe c (q i.succ)) f g)) +
      (h^2 * Y.symbol X f g - h *
      ((probe c (q i.succ)).symbol X f g + Y.symbol (probe c (q 0)) f g))) =
      polynomial c i.succ P (amplitude c.hbar (q i.succ)) f g
    rw [(hY X).2, (hY X).1, (hY (probe c (q 0))).2, (hY (probe c (q 0))).1]
    simp only [polynomial, ite_eq_right hz, X, h]
    linear_combination -(1/2 : ℂ) * (1 / (c.hbar : ℂ)) * hCross

end QG.Scalar.Measurements.Laboratory
