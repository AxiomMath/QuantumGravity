import QG.ScalarModel.BlackHoles.Epoch

/-! Volume V · The transported mean and covariance and the common composite subtraction. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

namespace Composite
variable {P : Shape} {δ : ℝ} {g : Geometry P δ} {w : Field x} {p : Prior}
variable {A : Continuation g J} {a : ℝ} {n : ℕ}

/-- The state is fixed at entrance. All marks of this reference use the
physical wait in linear, with independent runs for incompatible products. -/
structure Table (p : Prior) (w : Field x) (A : Continuation g J) (a : ℝ) (n : ℕ) where
  ρ : ℝ → State x.H
  initial : calibrated p w A a n ρ
  domains : ∀ f, Annular f → ∀ t, ∀ᶠ R in atTop,
    Integrable (fun s : ℝ => s^2) (linear w a R t f (ρ R))

variable (T : Table p w A a n)

def change (R t : ℝ) (f : Amp) :=
  R*(firstMoment (linear w a R t f (T.ρ R)) id-R*ell units f (A.y t))

def variance (R t : ℝ) (f : Amp) :=
  let μ := linear w a R t f (T.ρ R)
  (∫ u, (u-firstMoment μ id)^2 ∂μ)-normAmp f^2

def covariance (R t : ℝ) (f h : Amp) :=
  (variance T R t (f+h)-variance T R t (f-h))/4

variable {k : ℕ}
abbrev Data (k : ℕ) := Fin k → ℝ

def shift (R t : ℝ) (f : Fin k → Amp) (U : Data k → ℝ) :=
  let z := fun i => ell units (f i) (A.y t)
  let d := fderiv ℝ U z
  let h := fderiv ℝ (fderiv ℝ U) z
  let e := fun i => Pi.single i (1:ℝ)
  d (fun i => change T R t (f i)) +
    (∑ i, ∑ j, h (e i) (e j)*covariance T R t (f i) (f j))/2

/-- Input raw is the full trial mean in set units. -/
def prescription (read : ℝ → ℝ → (Fin k → Amp) → (Data k → ℝ) → ℝ → ℝ) :=
  ∀ f, (∀ i, Annular (f i)) → ∀ (U : Data k → ℝ), ContDiff ℝ 2 U →
    ∀ t, ∀ᶠ R in atTop, ∀ raw, read R t f U raw = raw - shift T R t f U/R^2

structure Setting (p : Prior) (w : Field x) (A : Continuation g J) (a : ℝ) where
  ref : ∀ n, Table p w A a n
  read : ℕ → ∀ k : ℕ, ℝ → ℝ → (Fin k → Amp) → (Data k → ℝ) → ℝ → ℝ
  fixed : ∀ n k, prescription (ref n) (read n k)

def measurements (p : Prior) (w : Field x) (A : Continuation g J) :=
  ∀ a, Nonempty (Setting p w A a)

theorem sameAdjustment (s : Setting p w A a) (n : ℕ) (f : Fin k → Amp)
    (hf : ∀ i, Annular (f i)) (U : Data k → ℝ) (hU : ContDiff ℝ 2 U) (t : ℝ) :
    ∀ᶠ R in atTop, ∀ v z, s.read n k R t f U v - s.read n k R t f U z = v-z := by
  filter_upwards [s.fixed n k f hf U hU t] with R h v z
  rw [h, h, sub_sub_sub_cancel_right]

end Composite

end BH

end QG.ScalarModel
