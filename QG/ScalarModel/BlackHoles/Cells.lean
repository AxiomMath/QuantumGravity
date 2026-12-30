import QG.ScalarModel.BlackHoles.Binding

/-! Volume V · Three prescribed exteriors and their actual spectral and moving-cut tests.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

namespace Body

structure Static where
  u : Function3
  smooth : ∀ n : ℕ, ContDiff ℝ n u
  sphere : ∀ r s, ‖r‖ = ‖s‖ → u r = u s
  core : ∃ a < (1:ℝ)/2, tsupport u ⊆ Metric.ball 0 a
  mass : (∫ r, (u r)^2) = 2*Real.pi

variable (s : Static)
def conformal (r : Space3) := 1+∫ a, s.u a^2/(4*Real.pi*‖r-a‖)
def stationary (r : Space3) := s.u r * conformal s r ^ (7/2:ℝ) / Real.sqrt Real.pi
def lowWave (k : Space3) := Complex.I * transform (stationary s) k / Real.sqrt (2*‖k‖)
def lowPrice := ∫ k, ‖k‖*‖lowWave s k‖^2

/-- A radial Schwartz filter given by its compactly supported smooth transform. -/
structure Narrow where
  τ : ℝ
  thin : τ ∈ Set.Ioc (0:ℝ) (1/2048)
  g : Four → ℂ
  smooth : ∀ n : ℕ, ContDiff ℝ n g
  nonzero : g ≠ 0 ∧ HasCompactSupport g
  radial : ∀ t p q, ‖p‖ = ‖q‖ → g (t,p) = g (t,q)
  taper : ℝ → ℝ
  smoothCut : ∀ n : ℕ, ContDiff ℝ n taper
  edges : ∀ u ≥ 0, taper u ∈ Set.Icc 0 1 ∧ (u ≤ 1/2 → taper u = 1) ∧ (1 ≤ u → taper u = 0)

def Narrow.filter (z : Narrow) (t : ℝ) (p : Space3) :=
  (∫ y : Four, cis (t*y.1+⟪p,y.2⟫_ℝ)*z.g y) / ((2*Real.pi:ℂ)^2)

def stationaryAmp (m : ℝ) (z : Option Narrow) : Amp :=
  fun k j => if j = sc then
    let a := match z with
      | none => 1
      | some d => d.taper (‖k‖/m^(1/10:ℝ))
    m*a*lowWave s k
  else 0

variable {n : ℕ}
def energy (c : Constants) (k : Shell n) := ∑ j, frequency c (k j)
def momentum (c : Constants) (k : Shell n) := c.length • ∑ j, k j

def filtered (z : Narrow) (c : Constants) (m : ℝ) (k : Shell n) :=
  let v := energy c k - lowPrice s*m
  let p := momentum c k
  let σ := m^(-1+2*z.τ)
  let ε := m^(-1+3*z.τ)
  if |v| ≤ ε ∧ ‖p‖ ≤ ε ∧ (n:ℝ) ≤ m^(5/2:ℝ) then
    z.filter (v/σ) (σ⁻¹ • p) else 0

def lowState (x : Realized c) (m : ℝ) (q : Option Narrow) (v : x.H.E) :=
  let a := x.F.D (dilate (c.length*m) (stationaryAmp s m q)) x.o
  ‖v‖ = 1 ∧ match q with
    | none => v = x.J a
    | some z => ∃ b > (0:ℝ), ∀ n, ∀ᵐ k ∂volume, ∀ i,
      x.F.wave n (ordinary x v) k i = b*filtered s z c m k*x.F.wave n a k i

def singlet (x : Realized c) (v : x.H.E) :=
  ∀ A : Lorentz, A.L (1,0) = (1,0) → x.Q.boosts A v = v

def hardShape (x : Realized c) (b : Radius) (z : Narrow) (m C : ℝ) (v : x.H.E) :=
  let u := ordinary x v
  ‖u‖ = 1 ∧ singlet x v ∧
  (∀ n, n ≠ 8 → x.F.wave n u =ᵐ[volume] 0) ∧
  ∃ g : Shell 8 → ℝ, (∀ n : ℕ, ContDiff ℝ n g) ∧
    (∀ k ∈ tsupport g, (∀ j, frequency c (k j)/m ∈ Set.Icc (1/25+1/C) (1/3-1/C)) ∧
      |energy c k-m| + ‖momentum c k‖ ≤ C*m^(-1+z.τ)) ∧
    ∀ᵐ k ∂volume, ∀ i, x.F.wave 8 u k i =
      if ∀ j, i j = sc then cis (b.b * energy c k ^ 2/2) * g k else 0

def mark (late : Bool) : ℝ := if late then 120 else 100
inductive Trial
  | fixed (profile : Static) (width : Option Narrow)
  | fall (width : Option Narrow)
  | bare (pulse late : Bool)

def Trial.narrow : Trial → Option Narrow
  | .fixed _ z | .fall z => z
  | .bare .. => none
def Trial.falling : Trial → Bool
  | .fixed .. => false
  | _ => true
def Trial.emitting : Trial → Bool
  | .bare .. => true
  | _ => false

variable (B : BH.System w f J F) (b : Radius) (t : Trial)
def totalMass (R : ℝ) := match t with
  | .bare j l => means B j R (mark l*R^3)
  | _ => R

def sphere (R : ℝ) := (if t.falling then dagger b.b else 1/2)*totalMass B t R

def exterior (R C : ℝ) (v : x.H.E) :=
  match t with
  | .fixed u q => lowState u x R q v
  | .fall none => v = x.o
  | .fall (some z) => hardShape x b z R C v
  | .bare j l => v = actual B.pair w j R (mark l*R^3)

def priceCell (R : ℝ) : Set Four :=
  let d := R^(1/32:ℝ)
  let H := (t.narrow.map (fun z => R^(-5/3+4*z.τ))).getD d
  let P := (t.narrow.map (fun z => R^(-1+4*z.τ))).getD d
  {p | |p.1/c.mass-R| ≤ H ∧ ‖p.2‖/c.mass ≤ P}

def hardChance (R δ : ℝ) (v : x.H.E) : ℝ≥0∞ :=
  let m := totalMass B t R
  let width := if t.narrow.isSome then δ*R else R^(1/32:ℝ)
  ∑' n, ∫⁻ k : Shell n, if |bandSum c k (Set.Ioi (m^(1/4:ℝ)))-m| ≤ width then
    ∑ j, ENNReal.ofReal (‖x.F.wave n (ordinary x v) k j‖^2) else 0

def accepted (R δ : ℝ) (v : x.H.E) :=
  singlet x v ∧ x.C.charge.P (priceCell (c := c) t R) v = v ∧
    (t.falling → ENNReal.ofReal (1-δ) ≤ hardChance B t R δ v)

def success (R ε : ℝ) (v : x.H.E) :=
  match t with
  | .bare j l =>
    (B.Y.μ (mark l*R^3) v).real {u | selected u ∧ active R u.1 ∧
      |shift u-origin B.Y j R| + |total u-B.Y.center j R| + ‖centre u‖ +
      R*|prompt u-Zstar B.Y j R| + |M u-Mstar B.Y j R| ≤ R^ε}
  | _ => 1

def sizeCost (R : ℝ) := match t with
  | .bare j l => R^2*oldEntropy B.pair F j (mark l)
  | _ => 0

def area (c : Constants) (m : ℝ) := 4*Real.pi*(2*m*c.length)^2

theorem fallEnergyWidth (z : Narrow) (p : Four)
    (h : p ∈ priceCell (c := c) (.fall (some z)) R) :
    |p.1/c.mass-R| ≤ R^(-5/3+4*z.τ) := h.1

end Body
end BH
end QG.ScalarModel
