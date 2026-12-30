import QG.Cosmology.Model.Parity
import QG.ScalarModel.Radiation

/-! Volume VI · Dyadic span of all marked translates and finite-rank anti-Wick compression.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

variable {L : ℝ} {H : Hilbert}

def dyadic (a : ℝ) : Prop := ∃ i : ℤ, a = 2 ^ i
def rounded (a b : ℝ) := dyadic b ∧ b ∈ Set.Icc (a/2) (2*a)

structure Edges (L : ℝ) where
  n : ℕ
  edge : Fin (n+1) → ℝ
  last : ℝ
  lower : Bool → ℝ
  grid : (∀ i, dyadic (edge i) ∧ edge i ∈ Set.Icc (K L ^ (0.5 : ℝ)/2)
    (2*K L ^ (0.75 : ℝ))) ∧ IsLeast (Set.range edge) last
  floor : rounded (L ^ (-11/20 : ℝ)) (lower true) ∧ rounded (L ^ (-4 : ℝ)) (lower false)

def harmonic (d : ℕ) (Y : Function3) : Prop :=
  (∀ j : ℕ, ContDiff ℝ j Y) ∧ grad2 Y = 0 ∧ ∀ r : ℝ, ∀ k, Y (r • k) = r ^ d * Y k

def polar (b : Component) (k : Space3) (i : Component) : ℝ :=
  match b, i with
  | .inr _, .inr _ => 1
  | .inl (p,q), .inl (r,s) =>
    TTproject k (Matrix.of fun l j => (kr l p * kr j q + kr l q * kr j p)/2) r s
  | _, _ => 0

def dyad (e : Edges L) (w : ℝ) (sites : Finset Space3) : Set Amp :=
  {f | ∃ y ∈ sites, ∃ b r d j Y, dyadic r ∧ e.lower (species b) ≤ r ∧ 2*r ≤ w ∧
    d ≤ ⌈K L ^ 4⌉₊ ∧ j ≤ ⌈K L ^ 4⌉₊ ∧ harmonic d Y ∧
    f = translate y (fun k i => if ‖k‖ ∈ Set.Ico r (2*r) then
      (‖k‖ ^ (j : ℕ) * Y (‖k‖⁻¹ • k) * polar b k i : ℝ) else 0)}

structure Modes where
  d : ℕ
  b : Fin d → Amp
  valid : ∀ i, Amplitude (b i)
  ortho : ∀ i j, pairAmp (b i) (b j) = if i = j then 1 else 0

def Modes.vector (P : Modes) (z : EuclideanSpace ℂ (Fin P.d)) := ∑ i, z i • P.b i
def Modes.project (P : Modes) (f : Amp) := ∑ i, pairAmp (P.b i) f • P.b i
def spans (P : Modes) (D : Set Amp) : Prop :=
  (∀ g ∈ D, P.project g =ᵐ[volume] g) ∧
    ∀ i, ∃ g ∈ Submodule.span ℂ D, P.b i =ᵐ[volume] g

def antiWick (F : Fock H 1) (P : Modes) (symbol : Amp → ℝ) (A : Op H) : Prop :=
  IsSelfAdjoint A ∧ ∀ f g, Amplitude f → Amplitude g →
    let gaussian := fun z : EuclideanSpace ℂ (Fin P.d) =>
      let w := P.vector z
      (symbol w : ℂ) * Complex.exp (pairAmp f w + pairAmp w g -
        (‖z‖ ^ 2 : ℝ)) / (Real.pi : ℂ) ^ P.d
    Integrable gaussian ∧ ⟪F.expVec f,A (F.expVec g)⟫_ℂ =
      Complex.exp (pairAmp f (g - P.project g)) * ∫ z, gaussian z

def rho (L : ℝ) (r : ℝ → ℝ) (C : Finset Space3) (y : Space3) :=
  1 - ∏ z ∈ C, (1 - r (‖y-z‖ / K L ^ 2))

def cubic (window : Function3) (q : Row) :=
  -(∫ y, window y * ∑ i, ∑ j, q (tt i j) y * partialD (q sc) i y * partialD (q sc) j y)/2 -
    2 * ∫ y, window y * iteratedDeriv 3 (fun t : ℝ => scalar3 (g (t • q)) y) 0 / 6

structure Symbol (p : Plane) (L : ℝ) (u : ℝ) (P : Modes) where
  value : Amp → ℝ
  bounded : ∃ C, ∀ z, |value (P.vector z)| ≤ C
  germ : ∃ δ > (0 : ℝ), ∀ f, Amplitude f →
    (∃ d, Launch p.ε d ∧ normAmp (f - traj p d u) < δ) →
    let v := P.project f
    value (L • v) = interaction p.e u v ∧
    Solve (Q p.e u v) (W p.e u v) (solved p.e u v) ∧
    dualPair (framed p.e.f u v).1 (Q p.e u v) false ∧
    dualPair (framed p.e.f u v).2 (Sigma p.e u v) false

end DS

end QG.ScalarModel
