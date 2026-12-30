import QG.ScalarModel.BlackHoles.Response

/-! Volume IV · Three masses, exposed powers, work of both switches and mean-field
comparison on the common physical spheres. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable {d : HighClock x f J} {E : Exhaustion F} {s : Schedule}
variable (b : Responses E s)
def average (μ : Measure Tag) (read : ∀ l, Labelled E l → ℝ) :=
  expect μ fun l => if v : valid s l then read l (b.value l v) else 0
def S_hold (μ : Measure Tag) (w : ℝ) := average b μ (fun _ B => hold B w)
def P_rel (μ : Measure Tag) (w : ℝ) := average b μ (fun _ B => radiated B w)
def S_terminal (μ : Measure Tag) (t w₁ w₂ : ℝ) :=
  average b μ (fun l B => stored B (age l t) (age l w₁) (age l w₂))
def P_in (μ : Measure Tag) (w : ℝ) := average b μ (fun l B =>
  let z := w-shift l
  B.law.expose (age l w) * powerIn B.A (B.h.η z)/(B.h.m z)^2)

inductive Entry where
  | density | flux | radial | angular

def stressRead (μ : Measure Tag) (entry : Entry) (p : Plane) :=
  average b μ fun l B =>
    let u := (p.1-shift l,p.2)
    let T := B.A.pressure u
    let g := background (E.static l.1) B.h.m
    B.law.expose (age l p.1) *
      match entry with
      | .density => T.1 0 0
      | .flux => T.1 1 0
      | .radial => (g u*T.1) 1 1
      | .angular => T.2

def workRead (μ : Measure Tag) (j : Idx) (p : Plane) :=
  4*Real.pi*p.2^2*average b μ fun l B =>
    let u := (p.1-shift l,p.2)
    let χ := fun w => B.law.expose (age l w)
    deriv χ p.1 * fieldN (E.static l.1) B.h.m u * (B.A.pressure u).1 0 j

def massAt (μ : Measure Tag) (ret : ℝ → ℝ) (p : Plane) :=
  ret p.1 + ∫ a in Set.Ioi p.2, 4*Real.pi*a^2*stressRead b μ .density (p.1,a)

def pressureF (μ : Measure Tag) (ret : ℝ → ℝ) (p : Plane) :=
  1-2*massAt b μ ret p/p.2

def lapseEq (μ : Measure Tag) (N F B : Radial) (p : Plane) :=
  let t := stressRead b μ
  let a := 4*Real.pi*p.2
  dr N p = a*N p*(t .radial p - (1-B p^2)*t .density p/F p) +
    a*B p*(1-B p^2)*t .flux p/(F p)^2 - dv B p/F p

def lengthFactor (N F B : Radial) (x y : ℝ) (w : ℝ) :=
  Real.exp (∫ a in x..y, dv B (w,a)/(N (w,a)*F (w,a)))

def correctionFlux (μ : Measure Tag) (N F B : Radial) (p : Plane) :=
  let L := fun y => lengthFactor N F B p.2 y p.1
  ((P_in b μ p.1 - P_rel b μ p.1)*limUnder atTop L +
    ∫ y in Set.Ioi p.2, workRead b μ 0 (p.1,y)*L y) / N p

def covariantBase (g : Block2) (d f a : ℝ) : Block2 :=
  let w := g 0 0*d + g 0 1*f
  let u := g 1 0*d + g 1 1*f
  !![w,u;u,a]

def Ubase (μ : Measure Tag) (N F B : Radial) (p : Plane) :=
  let u := correctionFlux b μ N F B p/(4*Real.pi*p.2^2)
  covariantBase (baseMetric N F B p) 0 u (-B p*(1-B p^2)*u/(N p*F p^2))

def workAngular (μ : Measure Tag) (N F B : Radial) (p : Plane) :=
  let g := baseMetric N F B
  let U := Ubase b μ N F B
  let slope := dv (fun q => N q*q.2^2*((g q)⁻¹*U q) 0 1) p
  (slope/N p - p.2^2*contraction (fderiv ℝ g p (0,1)) ((g p)⁻¹*U p*(g p)⁻¹)/2 +
    workRead b μ 1 p/(4*Real.pi*N p))/(2*p.2)

def Tgravity (μ : Measure Tag) (N F B : Radial) (p : Plane) : Stress :=
  let t := stressRead b μ
  (covariantBase (baseMetric N F B p) (t .density p) (t .flux p) (t .radial p) +
    Ubase b μ N F B p, t .angular p + workAngular b μ N F B p)

def hardMean (x : Realized c) (p : Charges x) (v : x.H.E) (w : ℝ) :=
  rawMean p.hard (ordinary x (elapsed x w v))

inductive Place where
  | far | fixed | horizon
  deriving DecidableEq

structure Reading (b : Responses E s) (μ : Measure Tag) (R a₀ da : ℝ)
    (hard : ℝ → ℝ) where
  N : Radial
  β : ℝ → ℝ
  shift : step (fun u => (1-β u)/2) 3 5
  ret : ℝ → ℝ
  balance : ∀ w, ret w = hard w-S_hold b μ w
  B : Radial
  common : ∀ p, B p = β (p.2/ret p.1)
  collar : ℝ
  extendsThrough : 0 < collar ∧ collar < 2
  A : ℝ → ℝ
  constraints : ∀ w ∈ Set.Icc a₀ (120*R^3), 0 < ret w ∧
    let F := pressureF b μ ret
    Tendsto (fun a => N (w,a)) atTop (𝓝 1) ∧
    (∀ a ≥ collar*ret w, 0 < N (w,a) ∧ lapseEq b μ N F B (w,a)) ∧
    collar*ret w < A w ∧ F (w,A w) = 0 ∧ 0 < dr F (w,A w) ∧
    (∀ a > A w, 0 < F (w,a)) ∧ 8 < da

variable {b} {μ : Measure Tag} {R a₀ da : ℝ} {hard : ℝ → ℝ}
variable (U : Reading b μ R a₀ da hard)
def Reading.g := baseMetric U.N (pressureF b μ U.ret) U.B
def Reading.T := Tgravity b μ U.N (pressureF b μ U.ret) U.B

def readMass (w : ℝ) : Place → ℝ
  | .far => U.ret w
  | .fixed => massAt b μ U.ret (w,da*R)
  | .horizon => U.A w/2

def localPower (p : Plane) :=
  -4*Real.pi*p.2^2*stressRead b μ .flux p - correctionFlux b μ U.N (pressureF b μ U.ret) U.B p
def readPower (w : ℝ) : Place → ℝ
  | .far => P_rel b μ w
  | .fixed => localPower U (w,da*R)
  | .horizon => localPower U (w,U.A w)/(1-2*dr (massAt b μ U.ret) (w,U.A w))

def timelike (w : ℝ) :=
  let p := (w,U.A w)
  deriv U.A w < 0 ∧ (U.T p).1 0 0 < 0 ∧
    sqLength (U.g p) (1,deriv U.A w) < 0 ∧
    ∀ᶠ a in 𝓝[<] (U.A w), pressureF b μ U.ret (w,a) < 0 ∧ U.B (w,a) = 1

def windows := Set.Icc (20:ℝ) 40 ∪ Set.Icc 60 80

def massTests (a : Pair J) (F : Barrier) (i : Bool) (ε : ℝ) :=
  let I := Set.Icc a₀ (120*R^3)
  (∀ t ∈ I, let y := t/R^3
            (∀ j, |readMass U t j/R - muLaw a F i y| ≤ ε) ∧
            |(U.ret t/R)^3 - ((mf a i)^3-3*alpha F*y)| ≤ ε ∧
            (∀ a ≥ U.collar*U.ret t,
              let p := (t,a)
              4*Real.pi*a^2*‖einstein U.g Prod.snd p-U.T p‖ ≤ R^(-3+ε)) ∧
            (R^(7/4:ℝ) ≤ t → timelike U t)) ∧
  (∀ j, let f := fun w => |deriv (fun v => readMass U v j) w+readPower U w j|
        IntegrableOn f I ∧ (∫ w in I, f w) ≤ ε/R) ∧
  ∀ y ∈ windows, ∀ j, let w := y*R^3
                      |R*(readMass U w j-readMass U (w+R) j)-alpha F/muLaw a F i y^2| ≤ ε

end BH
end QG.ScalarModel
