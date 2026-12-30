import QG.Scalar.Laboratory.Communication.Probes.PhysicalSymbol
import QG.Scalar.Laboratory.Communication.Probes.PlaneWave

/-! The four normal degrees after vacuum subtraction. A single
open leg occurs only for the spatial derivative paired with the
time-axis Wick correction. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert} {S : Sectors H} {R : Smoothing}

/-- These are scalar symbol estimates on the elementary cut. The
one and three leg terms include the indicated spatial derivatives.
The two and four leg terms are independent of the axis. -/
def NormalPrices (A : Shear c) (S : Sectors H) (R : Smoothing) : Prop :=
  (∀ j, SymbolPrice c S R (singleTerm A R j)) ∧
    SymbolPrice c S R (doubleTerm A R) ∧
    (∀ j, SymbolPrice c S R (linearTerm c R j * quadraticTerm A R)) ∧
    SymbolPrice c S R (quadraticTerm A R ^ 2)

theorem rowSymbol_time (A : Shear c) (R : Smoothing) :
    let h := 1 / (c.hbar : ℂ)
    rowSymbol A R 0 = (h^2) • ((4 : ℂ) • doubleTerm A R + quadraticTerm A R ^ 2) +
      (-2 * h) • (linearTerm c R 0 * quadraticTerm A R) := by
  intro h
  funext n p f g
  simp only [rowSymbol, sample, polynomial, ProbeTerm.mixed_zero, ite_true, h, doubleTerm,
    quadraticTerm, linearTerm, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  ring

theorem rowSymbol_space (A : Shear c) (R : Smoothing) (j : Axis) :
    let h := 1 / (c.hbar : ℂ)
    rowSymbol A R j.succ = h • (singleTerm A R j +
      (-1 : ℂ) • (linearTerm c R j.succ * quadraticTerm A R)) := by
  intro h
  funext n p f g
  simp only [rowSymbol, sample, polynomial, ite_eq_right (Fin.succ_ne_zero j), h, singleTerm,
    quadraticTerm, linearTerm, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem NormalPrices.rows {A : Shear c} (h : NormalPrices A S R) (j : Index) :
    SymbolPrice c S R (rowSymbol A R j) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  cases j using Fin.cases with
  | zero =>
    rw [rowSymbol_time]
    exact (((h₂.smul 4).add h₄).smul _).add ((h₃ 0).smul _)
  | succ j =>
    rw [rowSymbol_space]
    exact ((h₁ j).add ((h₃ j.succ).smul _)).smul _

end QG.Scalar.Measurements.Laboratory
