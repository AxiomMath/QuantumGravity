import QG.ScalarModel.BlackHoles.Pressure

/-! Volume IV · Finite complete multiplets, static tapered white and thermal references,
aperture power and exhaustion. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}

abbrev Multiplet := Species × ℕ
def spin (j : ModeIndex) : Multiplet := (j.type,j.degree)
def multiplicity (j : Multiplet) := 2*j.2 + 1

structure Taper where
  D : ℝ
  collar : ℝ
  limits : 12 < D ∧ collar ∈ Set.Ioo (3/2:ℝ) 2
  list : Finset Multiplet
  valid : ∀ i ∈ list, validMode i.1 i.2
  ζ : ℝ → ℝ
  fade : (∀ n : ℕ, ContDiff ℝ n ζ) ∧ Antitone ζ ∧
    (∀ x ∈ Set.Ioc (0:ℝ) (D/2), ζ (1-2/x) = 1) ∧ ∀ x ≥ 3*D/4, ζ (1-2/x) = 0
  σ : ℝ → ℝ
  cosPort : ℝ → ℝ
  angle : Multiplet → ℝ
  opening : (∀ n : ℕ, ContDiff ℝ n σ ∧ ContDiff ℝ n cosPort) ∧
    HasCompactSupport σ ∧ Function.Even σ ∧ Function.Even cosPort ∧
    (∀ k, σ k^2 + cosPort k^2 = 1) ∧ (∀ᶠ k in 𝓝 0, σ k = 0) ∧
    ∀ i, angle i ∈ Set.Icc 0 (Real.pi/2) ∧ (i ∉ list → angle i = 0)
  χ : Multiplet → ℝ → Wave
  A : Multiplet → Wave
  B : Multiplet → Wave
  jost : ∀ i ∈ list, ∀ k > 0,
    ContDiff ℝ 2 (χ i k) ∧
    (∀ t > (2:ℝ),
      let z := tortoise t
      (-iteratedDeriv 2 (χ i k) z) + ζ (1-2/t)*radialV i.1 i.2 t * χ i k z = (k:ℂ)^2*χ i k z) ∧
    asymptote (χ i k) k atBot 1 0 ∧ asymptote (χ i k) k atTop (A i k) (B i k) ∧
    ‖A i k‖^2-‖B i k‖^2 = 1

variable (d : Taper)
def amplitudeOpen (i : Multiplet) (k : ℝ) := d.σ k * Real.sin (d.angle i)
def capped (i : Multiplet) (k : ℝ) := ‖(d.A i k)⁻¹‖^2 * thermal k
def transmitted (ρ : ℝ) (i : Multiplet) (k : ℝ) := amplitudeOpen d i k^2*capped d i (ρ*k)
def spectralSum (f : Multiplet → ℝ → ℝ) :=
  ∑ i ∈ d.list, (multiplicity i : ℝ)*(∫ k in Set.Ioi (0:ℝ), f i k/(2*Real.pi))
def statRate := spectralSum d fun i k => k*capped d i k
def accepted (ρ : ℝ) := spectralSum d fun i k => k*transmitted d ρ i k
def variance (ρ : ℝ) := spectralSum d fun i k =>
  let b := transmitted d ρ i k
  k^2*b*(1+b)
def discrepancy (δ : ℝ) := ∀ ρ ∈ Set.Icc (0.97:ℝ) 1.01,
  |accepted d ρ - statRate d/ρ^2| ≤ δ

def profileWave (i : Multiplet) (k : ℝ) (hole : Bool) (p : Plane) :=
  let t := d.χ i k (tortoise p.2)
  let a := conj (d.A i k)
  cis (-k*p.1) * (if hole then t - d.B i k / a * conj t else conj t / a) /
    Real.sqrt (4*Real.pi*k)

inductive Bath where
  | ground | hartle | unruh
  deriving DecidableEq

def realCovariance (f : ℝ → Plane → ℂ) (n : ℝ → ℝ) (p q : Plane) :=
  limUnder (𝓝[>] (0:ℝ)) fun ε => ∫ k in Set.Ioi (0:ℝ),
    Real.exp (-ε*k)*(1+2*n k)*(f k p * conj (f k q)).re

def vacuumCovariance (b : Bath) (i : Multiplet) : Kernel :=
  fun p q => ∑ hole : Bool, realCovariance (fun k => profileWave d i k hole)
    (fun k => if b = .hartle ∨ (b = .unruh ∧ hole) then thermal k else 0) p q

def staticPressure (b : Bath) (S : ℝ → Stress) :=
  ∃ T : Multiplet → Plane → Stress,
    (∀ i ∈ d.list, wavePressure d.ζ i.1 i.2 staticMetric Prod.snd {p | 2 < p.2}
      (vacuumCovariance d b i) (T i)) ∧
    ∀ p : Plane, 2 < p.2 → S p.2 = ∑ i ∈ d.list, T i p

def joins (TB TH : ℝ → Stress) (Z : ℝ → Stress) :=
  ∃ u v, step u 3 5 ∧ step v 1 2 ∧ ∀ x > (2:ℝ),
    let h := (1-u x) • (TH x).1 + u x • (TB x).1
    let z := fun i j => (Z x).1 i j
    (Z x).1 = (1-v (x/d.D)) • h ∧ z 0 1 = 0 ∧ z 1 0 = 0 ∧
    deriv (fun r => (Z r).1 1 1) x + (z 1 1-z 0 0)/(x*(x-2)) + 2*(z 1 1-(Z x).2)/x = 0

structure Static (d : Taper) where
  b : ℝ → ℝ
  shift : step (fun r => (1-b r)/2) 3 5
  referenceB : ℝ → Stress
  referenceH : ℝ → Stress
  full : reference false referenceB ∧ reference true referenceH
  radial : Bath → ℝ → Stress
  states : ∀ b, staticPressure d b (radial b)
  Z : ℝ → Stress
  correction : Correction
  link : joins d (referenceB-radial .ground) (referenceH-radial .hartle) Z ∧
    calibrateZ Z correction
  S : ℝ → Stress
  change : ∀ x > (2:ℝ),
    let T := (Z x + radial .unruh x)
    let A : Block2 := !![1, -b x/(1-2/x); 0,1]
    S x = (A⁻¹*T.1*A,T.2)
  stationary : (∀ n : ℕ, ContDiffOn ℝ n S (Set.Ioi d.collar)) ∧
    (∀ x > d.collar, 4*Real.pi*x^2*(S x).1 1 0 = -statRate d) ∧
    big atTop (fun x => (S x).1 0 0) (fun x => x^(-4:ℤ)) ∧
    big atTop (fun x => |(S x).1 1 1| + |(S x).2|) (fun x => x^(-3:ℤ))

def growth (R : ℝ) := 2+Real.log (Real.log (Real.exp (Real.exp 1)+R))
def plateau (R : ℝ) (n : ℕ) := Set.Icc ((growth R)^(-(n:ℤ))) ((growth R)^n)

structure Exhaustion (F : Barrier) where
  design : ℕ → Taper
  static : ∀ j, Static (design j)
  exhaustion : Tendsto (fun j => (design j).D) atTop atTop ∧
    ∀ i : Multiplet, validMode i.1 i.2 → ∀ᶠ j in atTop, i ∈ (design j).list ∧
      ∀ k ∈ plateau (r j) 6, amplitudeOpen (design j) i k = 1
  rate : ∃ u > (0:ℝ), ∀ᶠ j in atTop,
    let a := statRate (design j)
    a ∈ Set.Ioo u 0.0001 ∧ discrepancy (design j) (0.0001*a)
  accuracy : Tendsto (fun j => statRate (design j)) atTop (𝓝 (alpha F)) ∧
    ∀ ε > (0:ℝ), ∀ᶠ j in atTop, discrepancy (design j) ε

end BH
end QG.ScalarModel
