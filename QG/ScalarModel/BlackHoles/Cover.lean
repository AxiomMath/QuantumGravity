import QG.ScalarModel.BlackHoles.LightClock
import QG.ScalarModel.Collections

/-! Volume IV · Covering energies, Planck-unit increments on the original vector and both
optical endpoint tests. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

def angularFiber (H : Harmonics) (j : ModeIndex) (n : Space3) : Component → ℝ :=
  if j.type = .scalar then Sum.elim (fun _ => 0) (fun _ => H.atMode j n)
  else Sum.elim (fun i => tensorHarmonic H j n i.1 i.2) (fun _ => 0)

def mode (H : Harmonics) (j : ModeIndex) (f : Wave) : Amp :=
  fun k i => f ‖k‖ * angularFiber H j (‖k‖⁻¹ • k) i / ‖k‖

structure Cover (R : ℝ) where
  indices : Finset ModeIndex
  full : ∀ i, i ∈ indices ↔ i.degree ≤ ⌊Real.log R⌋₊
  ζ : ModeIndex → ℝ → ℝ
  aperture : ∀ i ∈ indices,
    let A := (growth R)^12
    (∀ n : ℕ, ContDiff ℝ n (ζ i)) ∧ (∀ k, ζ i k ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ k ∈ plateau R 12, ζ i k = 1) ∧ tsupport (ζ i) ⊆ Set.Icc (2*A)⁻¹ (2*A)

variable {R : ℝ} (H : Harmonics) (B : Cover R)
def coverAxis (i : ModeIndex) (d : ℝ) :=
  mode H i fun k => cis (-k*d)*Real.sqrt (k/(2*Real.pi))*B.ζ i k

def detector (w : Field x) (ordinary : Bool) (f : Amp) : Spectrum x.H :=
  if ordinary then w.freeΦ f else w.Φ f

def conversionOp (x : Realized c) (ordinary : Bool) : Unitary x.H x.H :=
  if ordinary then x.J.symm else LinearIsometryEquiv.refl ℂ _

/-- Number for a possibly unnormalized packet. Both powers are applied
via bounded spectral approximants on their maximal domains. -/
def count (w : Field x) (o : Bool) (f : Amp) (v y : x.H.E) :=
  let A := conversionOp x o
  ∃ q p, Graph ((detector w o f).mult (fun e => ↑(e^2))) (A v) q ∧
    Graph ((detector w o (Complex.I • f)).mult (fun e => ↑(e^2))) (A v) p ∧
    A y = (4:ℝ)⁻¹ • (q+p-(2*normAmp f^2) • A v)

def raw (w : Field x) (o : Bool) (t d₁ d₂ : ℝ) (v y : x.H.E) :=
  ∃ z : ModeIndex → ℝ → x.H.E,
    (∀ j ∈ B.indices, IntervalIntegrable (z j) volume d₂ d₁ ∧
      ∀ u ∈ Set.uIcc d₂ d₁, count w o (dilate (length c R) (coverAxis H B j u))
        (elapsed x t v) (z j u)) ∧
    elapsed x t y = R⁻¹ • (∑ j ∈ B.indices, ∫ u in d₂..d₁, z j u)

def fluxLoss (a : Pair J) (F : Barrier) (i : Bool) (u v : ℝ) :=
  ∑' j, ∫ y in u..v, ∫ k in Set.Ioi (0:ℝ), k*occupation F j (muLaw a F i y*k)/(2*Real.pi)

def fractional (a : Pair J) (F : Barrier) (w : Field x) (i : Bool) (u v ε : ℝ) :=
  let t := 100*R^3
  let A := nominal R t (u*R^3)
  let D := nominal R t (v*R^3)
  let f := fluxLoss a F i u v
  f = muLaw a F i u - muLaw a F i v ∧ ∀ o, ∃ y,
    raw H B w o t A D (pulse a w i R) y ∧ ‖R⁻¹ • y - f • pulse a w i R‖ ≤ ε

def increments (P : Charges x) (v y : x.H.E) (R w₁ w₂ ε : ℝ) :=
  ∃ h₁ h₂ o₁ o₂, applied P.hard w₁ v h₁ ∧ applied P.hard w₂ v h₂ ∧
    applied (P.travelling R) w₁ v o₁ ∧ applied (P.travelling R) w₂ v o₂ ∧
    ‖y-(h₁-h₂)‖ ≤ R^(-1/2+ε) ∧ ‖y-(o₂-o₁)‖ ≤ R^(-1/2+ε)

variable {s : Schedule} {E : Exhaustion F} {μ : Measure Tag} {b : Responses E s}
variable {t₀ d : ℝ} {V : ℝ → ℝ}
def precise (w : Field x) (P : Charges x) (U : Reading b μ R t₀ d V)
    (v : x.H.E) (w₁ w₂ y₁ y₂ ε : ℝ) (measured : Bool) :=
  let t := 100*R^3
  let S := S_terminal b μ t w₁ w₂
  let err := if measured then R^(-9/8+ε) else R^(-3/2+ε)
  let L := fun j t => U.ret t-readMass U t j
  |S| ≤ R^(-1/2+ε) ∧ ∀ o, ∃ y z,
    raw H B w o t (y₁/R) (y₂/R) v y ∧ raw H B w o t (y₁/R) (y₂/R) x.o z ∧
    (¬measured → increments P v y R w₁ w₂ ε) ∧
    ∀ j, |readMass U w₁ j-readMass U w₂ j -
      ((⟪v,y⟫_ℂ-⟪x.o,z⟫_ℂ).re + S + (L j w₂-L j w₁))| ≤ err

variable {k : HighClock x f J} {Y : Analysis w a k} {travel : Travel E k.s}
def endpointTests (P : Charges x) (i : Bool) (ε gap : ℝ) (D : NullDates Y travel i R)
    (U : Reading b μ R t₀ d V) :=
  let t := 100*R^3
  let v := pulse a w i R
  (∀ w₁ ∈ Set.Icc t₀ t, ∀ w₂ ∈ Set.Icc w₁ t, ∃ y₁ y₂,
    endpoints Y travel i R t w₁ y₁ ∧ endpoints Y travel i R t w₂ y₂ ∧ y₂ ≤ y₁ ∧
    precise H B w P U v w₁ w₂ y₁ y₂ ε false) ∧
  ∀ w₁ ∈ interiorTimes R t gap, RayTest D U.ret w₁ ε ∧
    ∀ w₂ ∈ interiorTimes R t gap, w₁ ≤ w₂ →
      precise H B w P U v w₁ w₂ (D.endpoint t w₁) (D.endpoint t w₂) ε true

end BH
end QG.ScalarModel
