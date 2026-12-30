import QG.ScalarModel.BlackHoles.Admission

/-! Volume V · Delayed packets, finite optical compression, resonant relays and guide
spans. -/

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

open RecordTape Page
namespace Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable (t : Schedule F d R s₀)

def Lw (d : Mesh) (R : ℝ) := R^(1+d.ζ)
def guideWidth (d : Mesh) (R : ℝ) := R^(1+d.ζ/2)
def portTime (u : t.Port) := t.date u + 4*Lw d R
def retTime (u : t.Port) := portTime t u - Lw d R
def price (u : t.Port) := massLevel d R (t.freq u)
def relays (d : Mesh) (R : ℝ) := ⌈2*Lw d R*(1+Real.log R)^2/R⌉₊

def unitBump (g : ℝ → ℝ) :=
  (∀ m : ℕ, ContDiff ℝ m g) ∧ Function.Even g ∧
    (∫ u, (g u)^2) = 1 ∧ tsupport g ⊆ Set.Ioo (-1) 1

def Bplus (f : Wave) : Wave :=
  fun x => (∫ p, cis (x*p)*f p)/Real.sqrt (2*Real.pi)

def positivePlateau (g : ℝ → ℝ) (u a b v : ℝ) :=
  (∀ j : ℕ, ContDiff ℝ j g) ∧ (∀ p, g p ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ p ∈ Set.Icc a b, g p = 1) ∧ tsupport g ⊆ Set.Icc u v

structure Aperture (d : Mesh) (R : ℝ) where
  cut : ℝ → ℝ
  plateau : positivePlateau cut 0.6 0.7 4.5 5.4
  η : ℝ → ℝ
  band : positivePlateau η (gap d R/4) (0.4*gap d R) (2*bandwidth R) (3*bandwidth R)
  G : ℝ → ℝ → ℝ
  flow : ∀ y, G 0 y = y ∧ ∀ b,
    let r := G b y/Lw d R
    HasDerivAt (fun a => G a y) (2*cut r*Real.log r) b

variable {t} (a : Aperture d R)
def aperture (f : Wave) : Wave :=
  let y := Bplus (fun k => a.η k * f k)
  fun k => a.η k * ((∫ x in Lw d R/2..6*Lw d R, cis (-k*x)*y x)/Real.sqrt (2*Real.pi))

def zForm (f g : Wave) :=
  let W := fun x => 2*a.cut (x/Lw d R)*Real.log (x/Lw d R)
  (-(∫ x, W x * (conj (Bplus (fun k => k*f k) x)*Bplus g x +
    conj (Bplus f x)*Bplus (fun k => k*g k) x))/2)

structure Optics (a : Aperture d R) where
  n : ℕ
  V : (Dits n).E → Wave
  unit : ∀ u v, waveGram (V u) (V v) = ⟪u,v⟫_ℂ ∧ positiveBand (V u)
  eigen : ∀ j, ∃ r ≥ (1:ℝ)/2, aperture a (V (ket j)) =ᵐ[volume] r • V (ket j)
  all : ∀ f, MemLp f 2 volume → ∀ r ≥ (1:ℝ)/2, aperture a f =ᵐ[volume] r • f →
    ∃ v, V v =ᵐ[volume] f
  H : Op (Dits n)
  Z : Spectrum (Dits n)
  forms : ∀ u v, ⟪u,H v⟫_ℂ = waveGram (V u) (fun k => k*V v k) ∧
    ∃ y, Graph Z.operator v y ∧ ⟪u,y⟫_ℂ = zForm a (V u) (V v)

structure Route (t : Schedule F d R s₀) where
  slit : Aperture d R
  light : Optics slit
  packet : ℝ → ℝ
  shape : unitBump packet ∧ tsupport packet ⊆ Set.Ioo (-1/2) (1/2) ∧
    ∀ y, HasSum (fun k : ℤ => (packet (y+k*d.v))^2) (1/d.v)
  delay : ℝ → ℝ
  kernel : smoothDensity delay 0 (R^(5/2:ℝ))
  m : ℝ → ℝ
  smooth : ∀ q, m q = ∫ s, delay s * meanEnergy t (q-s)
  recv : t.Port → ℝ
  delivered : StrictMono recv ∧ ∀ u,
    recv u - portTime t u = slit.G (m (recv u)) (4*Lw d R) - Lw d R
  g : ℝ → ℝ
  guide : unitBump g

variable (L : Route t)
def packet (u : t.Port) (q : ℝ) : Wave :=
  fun k => L.packet ((k-price t u)/gap d R) / Real.sqrt (gap d R) *
    cis (-k*Lw d R-(k-price t u)*(q-portTime t u))
def detuned (u : t.Port) (q : ℝ) (n : ℕ) : Wave :=
  fun k => (k-price t u)^n * Real.sqrt (guideWidth d R) * L.g (guideWidth d R*(k-price t u)) *
    cis (-k*L.slit.G (L.m (L.recv u)) (4*Lw d R) - (k-price t u)*(q-L.recv u))
def guideList (u : t.Port) (q : ℝ) : Submodule ℂ Wave :=
  Submodule.span ℂ {g | ∃ n ≤ ⌈Real.log R⌉₊, g = detuned L u q n}

def optical (q : ℝ) (u v : (Dits L.light.n).E) :=
  let Y := L.light.Z.bounded (forward 1 (L.m q))
  ∃ w, Graph L.light.Z.operator u w ∧
    v = Y (L.light.H (Y.adjoint u)) + deriv L.m q • w - L.light.H u

def receive (j cap bound : ℕ) (x : ℕ × ℕ × ℕ) :=
  let (l,k,c) := x
  if l+k ≤ bound ∧ j*k ≤ c+j*l ∧ c+j*l ≤ cap+j*k then (k,l,c+j*l-j*k) else x

theorem guard (j cap b n l k : ℕ) (h : b < l+k) :
    receive j cap b (l,k,n) = (l,k,n) := by
  simp [receive, Nat.not_le.mpr h]
end Driven

end BH
end QG.ScalarModel
