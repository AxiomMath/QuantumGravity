import QG.ScalarModel.BlackHoles.CompositeRead
import QG.ScalarModel.Transport

/-! Volume V · Passive section and gauge descriptions, tangents at both ends, and
second-order calibration on finite marked lists. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Transport

variable {c : Constants} {H : Hilbert}

def inSection (A : SectionChange) (T : Label → Label → Request H) (y u : Label) :=
  let z := A.chart.symm y
  T z ((A.tangent z).symm u)

def linearized (A B : SectionChange) (z y : Label) (P : Label ≃L[ℝ] Label) :=
  ((A.tangent z).symm.trans P).trans (B.tangent y)

def surface (x : Realized c) (z : Label) : Four :=
  (x.θ.classical.localChart.energy z, momentum3 z)

/-- Test zero surface charge and its variation on every regular
one-parameter change of reduced data at the marked solution. -/
def proper (x : Realized c) (u : Four ≃ Four) (Q : Label → Four) (z : Label) :=
  zeroEnd u (surface x z) (Q z) ∧
    ∀ v : Label, HasDerivAt (fun t : ℝ => Q (z+t • v) - surface x (z+t • v)) 0 0

def inGauge (u : Four ≃ Four) (T : Label → Four → Request H) (z : Label) (p : Four) :=
  T z (u p)

def passive (x : Realized c) :=
  let D := x.θ.classical.transitions
  (∀ A ∈ D, ∀ z ∈ A.source, ∀ T : Label → Label → Request x.H, ∀ v,
    inSection A T (A.chart z) (A.tangent z v) = T z v ∧
    ∀ B ∈ D, ∀ y ∈ B.source, ∀ P,
      (linearized A B z y P).symm (B.tangent y v) = A.tangent z (P.symm v)) ∧
  (∀ A ∈ D, ∀ B ∈ D, ∀ C ∈ D, second A B C →
    ∀ z ∈ A.source, A.chart z ∈ B.source → ∀ T : Label → Label → Request x.H, ∀ v,
      inSection B (inSection A T) (C.chart z) v = inSection C T (C.chart z) v) ∧
  ∀ u Q z, proper x u Q z → ∀ T : Label → Four → Request x.H, ∀ p,
    inGauge u T z (u.symm p) = T z p ∧
    (Installed x (inGauge u T z (u.symm p)) ↔ Installed x (T z p))

theorem sameStock (A : SectionChange) (T : Label → Label → Request H) (z v : Label) :
    (inSection A T (A.chart z) (A.tangent z v)).stock = (T z v).stock := by
  simp [inSection]

theorem inverseAt (A B : SectionChange) (z y v : Label) (P : Label ≃L[ℝ] Label) :
    (linearized A B z y P).symm (B.tangent y v) = A.tangent z (P.symm v) := by
  simp [linearized]

open BH.Composite

variable {k : ℕ}

def adjustment (f : Data k → ℝ) (z w : Data k) (H : Fin k → Fin k → ℝ) :=
  let e := fun i => Pi.single i (1 : ℝ)
  fderiv ℝ f z w + (∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) z (e i) (e j) * H i j)/2

def newMean (C : Data k → Data k) (z w : Data k) (H : Fin k → Fin k → ℝ) : Data k :=
  fun i => adjustment (fun u => C u i) z w H

def newCovariance (C : Data k → Data k) (z : Data k) (H : Fin k → Fin k → ℝ)
    (i j : Fin k) :=
  let d := fderiv ℝ C z
  ∑ a, ∑ b, d (Pi.single a 1) i * H a b * d (Pi.single b 1) j

/-- Work on the regular finite probes first, before exhausting their lists. -/
def priorInvariant :=
  ∀ k (C D : Data k → Data k) (z : Data k),
    ContDiffAt ℝ 2 C z → ContDiffAt ℝ 2 D (C z) →
    (∀ᶠ p in 𝓝 z, D (C p) = p) →
    ∀ (f : Data k → ℝ), ContDiffAt ℝ 2 f z → ∀ w H,
      adjustment (f ∘ D) (C z) (newMean C z w H) (newCovariance C z H) = adjustment f z w H

open BH in
theorem actualShift {x : Realized c} {J δ a : ℝ} {P : BH.Shape} {g : BH.Geometry P δ}
    {w : Field x} {p : Prior} {A : Continuation g J} {n : ℕ}
    (T : Table p w A a n) (R t : ℝ) (f : Fin k → Amp) (F : Data k → ℝ) :
    shift T R t f F = adjustment F (fun i => ell units (f i) (A.y t))
      (fun i => change T R t (f i)) (fun i j => covariance T R t (f i) (f j)) := rfl

end Transport

end QG.ScalarModel
