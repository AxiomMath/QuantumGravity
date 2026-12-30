import QG.ScalarModel.Packets

/-! Null Gram calibration and ordered nilpotent division. See `eq:pole` and `eq:marks` in
the exposition. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c} {n : ℕ}

inductive MarkKind where
  | real | imaginary | both
  deriving DecidableEq

def pole (x : Realized c) : Op x.H := x.C.charge.P {p | 0 < p.1 ∧ p.1 = ‖p.2‖}

def realAmplitude (f : Amp) := (2 : ℝ)⁻¹ • (f + realMate f)
def imagAmplitude (f : Amp) := (-Complex.I / 2) • (f - realMate f)

variable (w : Field x)

def MarkReal (f : Amp) (v u : x.H.E) (j : MarkKind) : Prop :=
  let d₀ := fun a => HasDerivAt (fun t : ℝ => w.W (t • f) v) a 0
  let d₁ := fun b => HasDerivAt (fun t : ℝ => w.W (t • Complex.I • f) v) (Complex.I • b) 0
  match j with
  | .real => d₀ u
  | .imaginary => d₁ u
  | .both => ∃ a b, d₀ a ∧ d₁ b ∧ u = (2 : ℝ)⁻¹ • (a+b)

def MarkGraph (j : MarkKind) (f : Amp) (v u : x.H.E) : Prop :=
  ∃ a b, MarkReal w (realAmplitude f) v a j ∧ MarkReal w (imagAmplitude f) v b j ∧
    u = a + Complex.I • b

def inBand (a b : ℝ) (f : Amp) := ∀ᵐ k ∂volume, ‖k‖ ∉ Set.Icc a b → f k = 0

structure Residues (p : Packets x) (f : Factors x) (w : Field x) where
  D : MarkKind → Amp → PartialOp x.H
  operator : ∀ j z, Amplitude z → ∀ v u, Graph (D j z) v u ↔ MarkGraph w j z v u
  vacuum : MarkKind → Amp → x.H.E
  derivative : ∀ j z, Annular z → Graph (D j z) x.o (vacuum j z)
  extend : ∀ j z y, L2Limit (atTop : Filter ℕ) z y →
    Tendsto (fun i => vacuum j (z i)) atTop (𝓝 (vacuum j y))
  z : MarkKind → Amp → Amp
  undo : MarkKind → Amp → Amp
  linear : ∀ j g h, Amplitude g → Amplitude h → ∀ a : ℂ,
    z j (a • g + h) =ᵐ[volume] a • z j g + z j h
  multiplier : ∀ j g, Amplitude g → ∀ χ : Space3 → ℂ, IsBoundedBorel χ →
    z j (fun k => χ k • g k) =ᵐ[volume] fun k => χ k • z j g k
  positive : ∀ j g, Amplitude g → Amplitude (z j g) ∧ Amplitude (undo j g) ∧
    z j (undo j g) =ᵐ[volume] g ∧ (0 < normAmp g → 0 < pairAmp g (z j g))
  gap : ∃ δ : ℝ, δ < 1/2 ∧ ∀ j g, Amplitude g → normAmp (z j g - g) ≤ δ * normAmp g
  image : ∀ j g, Amplitude g → pole x (vacuum j g) = f.particle (p.single (z j g))
  full : ∀ v, pole x v = v ↔ ∃ g, Amplitude g ∧ v = f.particle (p.single g)
  spectral : ∀ g, Amplitude g → x.energyMap (f.particle (p.single g)) = p.single g
  bounds : ∀ a b : ℝ, 0 < a → a < b → ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ j g,
    Amplitude g → inBand (a/L) (b/L) g →
    normAmp (z j g - g) ≤ L ^ (-2+ε) * normAmp g ∧
      ‖vacuum j g - pole x (vacuum j g)‖ ≤ L ^ (-1+ε) * normAmp g

def PoleCorrelation : Prop :=
  ∀ f g : Slice, ∀ χ : Four → ℂ, Continuous χ → HasCompactSupport χ →
    ∃ v : Slice → ℝ → x.H.E,
      (∀ h L, 0 < L →
        let A := w.Φ (dilate L (amplitude c.hbar (0,h)))
        ∃ u, Graph A.operator x.o u ∧ v h L = c.hbar • (u - ⟪x.o,u⟫_ℂ • x.o)) ∧
      Tendsto (fun L => ⟪v f L, x.C.charge.bounded (fun p => χ ((L/c.hbar) • p)) (v g L)⟫_ℂ)
        atTop (𝓝 ((c.hbar/2 : ℝ) * ∫ k, χ (nullVec k) *
          (∑ i, conj (fourierSlice f k i) * fourierSlice g k i) / ‖k‖))

variable {w : Field x} {p : Packets x} {f : Factors x}

def markList (z : Residues p f w) (j : Fin n → MarkKind) (g : Fin n → Amp)
    (A : Finset (Fin n)) : List (PartialOp x.H) :=
  (A.sort (· ≤ ·)).map fun i => z.D (j i) (g i)

def Divided (z : Residues p f w) (j : Fin n → MarkKind) (g : Fin n → Amp) (v : x.H.E) : Prop :=
  ∃ a b : Finset (Fin n) → x.H.E,
    (∀ A, QG.Targets.Evaluates (markList z j g A) x.o (a A) ∧
      ∑ B ∈ A.powerset, ⟪x.o,a B⟫_ℂ • b (A \ B) = a A) ∧
    Real.sqrt n.factorial • v = b Finset.univ

structure Ends (z : Residues p f w) where
  C : ∀ n, (Fin n → MarkKind) → ℝ → Sector n → x.H.E
  normalized : ∀ n j t g, (∀ i : Fin n, Annular (g i)) →
    Divided z j (fun i => freeFlight t (z.undo (j i) (g i)))
      (C n j t (invariant c (productLabel g)))
  extendsBy : ∀ n j t, ∃ B : ℝ, ∀ u, Ordered (cartesian c u) →
    ‖C n j t u‖ ≤ B * normSector (cartesian c u) ∧ ∀ v, Ordered (cartesian c v) → ∀ a : ℂ,
      C n j t (a • u + v) = a • C n j t u + C n j t v

abbrev EndKind (n : ℕ) := Option (Fin n → MarkKind)

def Ends.column {z : Residues p f w} (m : Ends z) (j : EndKind n) (t : ℝ) (u : Sector n) :=
  match j with
  | none => x.F.free t (p.inject n u)
  | some a => m.C n a t u

end QG.ScalarModel
