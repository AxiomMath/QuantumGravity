import QG.ScalarModel.BlackHoles.Retarded

/-! Volume IV · Dated signed current response and delayed mass history before any
measurement. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {d : Taper} {S : Static d} {l : Tag} {h : Trial S l}

variable (A : Currents h)
def powerIn (σ : ℝ) :=
  ∑ i ∈ d.list, (multiplicity i:ℝ)*(A.N i σ σ).re

def spliced (i : Multiplet) (v u : ℝ) :=
  let switch : ℝ := if v = u then (deriv A.angle v)^2/(8*Real.pi)
    else (1-Real.cos (A.angle v-A.angle u))/(4*Real.pi*(v-u)^2)
  (Real.sin (A.angle v)*Real.sin (A.angle u)) • A.excess i v u + (switch:ℂ)

def apertureImpulse (d : Taper) (i : Multiplet) (x : ℝ) :=
  ∫ k in Set.Ioi (0:ℝ), cis (-k*x)*amplitudeOpen d i k*Real.sqrt (2/k)/(2*Real.pi)

def timeKernel (q : ℝ → ℝ) (i : Multiplet) (v u : ℝ) :=
  let f := fun t => q t * apertureImpulse d i t
  ∫ p : Plane, f (v-p.1)*conj (f (u-p.2))*spliced A i p.1 p.2

def signedRate (q : ℝ → ℝ) (v : ℝ) :=
  ∑ i ∈ d.list, (multiplicity i:ℝ) *
    (Complex.I*deriv (fun y => timeKernel A q i y v) v).re

def jN := signedRate A 1
def releaseAngle (χ : ℝ → ℝ) (U v : ℝ) :=
  Real.pi/2*(χ (v/K l) + (1-χ (v/K l))*A.θ ((U-v)/K l))
def msharp (cut : ℝ → ℝ) (U : ℝ) :=
  M l - (∫ v in Set.Ioi (0:ℝ),
    Real.sin (Real.pi/2*A.θ ((U-v)/K l)) ^ 2 * signedRate A cut v)/M l

def frozen (d : Taper) (i : Multiplet) (a : ℝ) :=
  ∫ k in Set.Ioi (0:ℝ), k*Real.cos (k*a)*capped d i k/(2*Real.pi)
def regularResponse (B : ℕ → ℝ) (c₀ : ℝ) :=
  let m := M l
  let I := Set.Icc (0:ℝ) (last l)
  let stamps := h.η '' ((fun u => m*u) '' I)
  (∀ v ∈ I, ρ h v ∈ Set.Icc 0.97 (1+B 0/m^2) ∧
    ∀ i : ℕ, 0 < i → |iteratedDeriv i (ρ h) v| ≤ B i/m^2) ∧
  (∀ t ∈ stamps, |powerIn A t - statRate d| ≤ B 0/(h.m (h.t t))^2) ∧
  ∀ i ∈ d.list, ∀ t ∈ stamps, ∀ u ∈ stamps, t ≤ u →
    let a := u-t
    let E := Real.exp (-c₀*(t-h.start))*Real.log (2+a)/(1+a)
    let m₂ := h.m (h.t u)^2
    let diff := fun p : Plane => A.N i p.1 p.2 - frozen d i (p.1-p.2)
    (a ≤ 1 → ∀ j : ℕ, ‖iteratedFDeriv ℝ j diff (t,u)‖ ≤ B j/m₂) ∧
    (1 ≤ a → ‖A.N i t u‖ ≤ B 0*((1+a)^(-2:ℤ)+E) ∧
      ‖diff (t,u)‖ ≤ B 0*(m₂⁻¹/(1+a)+E))

structure Feedback (A : Currents h) where
  D : ℝ
  delayMargin : 8 < D
  p : ℝ → ℝ
  prompt : step (fun t => 1-p t) (1/4) (1/2)
  cut : ℝ → ℝ
  shorten : step (fun t => 1-cut t) (K l/8) (K l/4)
  β : ℝ → ℝ
  ramp : step β (8*K l) ((8+D)*K l) ∧ ∀ t, deriv β t ≤ 2/(D*K l)
  start : ℝ → ℝ
  f : ℝ → ℝ
  initial : smoothDensity f 1 2 ∧
    (∀ z, h.η z ≤ -1 → start z = M l) ∧
    ∀ z, -1 ≤ h.η z → z ≤ (8+D)*K l*M l →
      HasDerivAt start (-(h.turn (h.η z)/(start z)^2)*
        ∫ y, f y * powerIn A (h.η z-y)) z
  law : ∀ U ≤ last l-8*K l,
    h.m (M l*U) = (1-β U)*start (M l*U) + β U*msharp A (fun t => cut |t|) U
  endRate : ∃ γ, step γ (last l-8*K l) (last l-7*K l) ∧
    ∀ U ∈ Set.Icc (last l-8*K l) (last l+2),
      HasDerivAt h.m ((1-γ U)/M l*deriv (msharp A (fun t => cut |t|)) U -
        γ U*statRate d/(h.m (M l*U))^2) (M l*U)
  expose : ℝ → ℝ
  gate : step expose ((8+D)*K l) (2*(8+D)*K l)

variable {F : Barrier}
structure Labelled (E : Exhaustion F) (l : Tag) where
  h : Trial (E.static l.1) l
  A : Currents h
  law : Feedback A

variable {E : Exhaustion F}
def released (b : Labelled E l) (U v : ℝ) := Real.sin (releaseAngle b.A b.law.p U v)
def stored (b : Labelled E l) (U a t : ℝ) :=
  (∫ v in a..t, (1-released b U v^2)*jN b.A v)/M l
def hold (b : Labelled E l) (w : ℝ) :=
  stored b (age l w) 0 (age l w)
def radiated (b : Labelled E l) (w : ℝ) := jN b.A (age l w)/(M l)^2
def valid (s : Schedule) (l : Tag) :=
  s.floor ≤ l.1 ∧ total l ∈ Set.Icc (r l.1/2) (2*r l.1) ∧
    l.2.2.1 ∈ Set.Icc (0:ℝ) (1/8)

structure Responses (E : Exhaustion F) (s : Schedule) where
  value : ∀ l, valid s l → Labelled E l
  bound : ℕ → ℕ → ℝ
  exponent : ℕ → ℝ
  estimates : ∀ j, 0 < exponent j ∧ ∀ (l : Tag) v, l.1 = j →
    regularResponse (value l v).A (bound j) (exponent j)
  slow : ∀ n, subpower atTop r (fun j => bound j n) 0

end BH
end QG.ScalarModel
