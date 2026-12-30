import QG.ScalarModel.BlackHoles.Release

/-! Volume V · Relative variation on the two incident solutions, static interpolation and
masked power response. -/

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
namespace Late

def oneWave {k : ℝ} {i : ModeIndex} (u : Jost i.type i.degree k)
    (b : ℝ → ℝ) (m : ℝ) (left : Bool) (p : Plane) :=
  let x := p.2/m
  let r := u.χ (tortoise x)
  let shift := tortoise 5 - ∫ s in (5:ℝ)..x, b s/(1-2/s)
  let χ := if left then r-u.B/conj u.A*conj r else conj r/conj u.A
  cis (-k*(p.1/m+shift))*χ

def comparison (F : Barrier) (i : ModeIndex) (k m : ℝ) (b : ℝ → ℝ)
    (left : Bool) (Y : Plane → ℂ) :=
  ∃ u : Jost i.type i.degree k, u.A = F.A i.type i.degree k ∧ u.B = F.B i.type i.degree k ∧
    ∀ p, 2*m < p.2 → Y p = oneWave (i := i) u b m left p

def variation (g : Base) (i : ModeIndex) (Y : Plane → ℂ) (S : Plane → Stress)
    (U : Set Plane) :=
  let E := potential (fun _ => 1) i.type i.degree g Prod.snd
  let D := fun p q => (Y p*conj (Y q)).re
  ∃ A B, jacobi (fun _ => 1) i.type i.degree g Prod.snd (fun p => D p p) U A B ∧
    ∀ p ∈ U, let h := (g p)⁻¹
             let q := h*mixed D p*h - ((contraction h (mixed D p)+E p*D p p)/2) • h - A p
             S p = (4*Real.pi*p.2^2)⁻¹ • (q*g p,-p.2*B p/4)

def vacMetric (m : ℝ) (b : ℝ → ℝ) :=
  baseMetric (fun _ => 1) (fun p => 1-2*m/p.2) (fun p => b (p.2/m))

def entries (g : Block2) (S : Stress) : Plane := (S.1 0 0, (g*S.1) 1 1)
def calibrated (F : Barrier) (i : ModeIndex) (k : ℝ) (b : ℝ → ℝ)
    (Q : ℝ → Plane) :=
  let g := vacMetric 1 b
  ∃ (A : Bool → Plane → ℂ) (U : Bool → Plane → Stress) (β : ℝ → ℝ),
    step β 3 5 ∧
    (∀ h, comparison F i k 1 b h (A h) ∧ variation g i (A h) (U h) {p | 2 < p.2}) ∧
    (∀ n : ℕ, ContDiffOn ℝ n Q (Set.Ioi 1.98)) ∧
    ∀ x > (2:ℝ),
      let S := β x • U true (0,x) - (1-β x) • U false (0,x)
      let D := k^2*Γ F i.type i.degree k
      Q x = D⁻¹ • entries (g (0,x)) S ∧ 4*Real.pi*x^2*S.1 1 0 = -D

/-- Each line carries its expectation including the probability of the
setting. Only the stationary comparison term needs a further probability. -/
structure Line where
  i : ModeIndex
  j : ℕ
  scale : ℝ
  gap : ℝ
  mass : ℝ
  positive : 1 ≤ j ∧ 0 < scale ∧ 0 < gap ∧ mass ∈ Set.Icc 0 1
  flux : ℝ → ℝ

def freq (l : Line) := l.j*l.gap
def coeff (F : Barrier) (l : Line) (D u : ℝ) :=
  let z := D*freq l
  D^2*l.flux u - l.mass*D*l.gap/(2*Real.pi)*z*Γ F l.i.type l.i.degree z*thermal z

structure Data (F : Barrier) where
  M : ℝ → ℝ
  power : ℝ → ℝ
  lines : List Line
  mask : ModeIndex → ℝ → ℝ
  list : Finset ModeIndex
  complete : Driven.completeLines list
  smooth : ∀ i, positiveBand (fun k => ↑(mask i k)) ∧ (i ∉ list → mask i = 0)
  design : Taper
  S : Static design
  X : ℝ
  edge : 2*design.D < X
  taper : ℝ → ℝ
  step : BH.step taper 1 2
  Q : ModeIndex → ℝ → ℝ → Plane
  relative : ∀ i ∈ list, ∀ k > 0, calibrated F i k S.b (Q i k)
  on : ℝ → ℝ

variable (D : Data F)
def correction (p : Plane) :=
  let m := D.M p.1
  let x := p.2/m
  (D.lines.map fun l =>
    let h := freq l
    (D.mask l.i (l.scale*h)^2*coeff F l m p.1) • D.Q l.i (m*h) x).sum

def response (p : Plane) :=
  let m := D.M p.1
  let x := p.2/m
  ((1-D.taper (x/D.X))/m^4) •
    (entries (vacMetric 1 D.S.b (0,x)) (D.S.S x) + D.on p.1 • correction D p)

def calibratedLimit (d : Exhaustion F) (v : ℝ) :=
  Tendsto (fun j => ∫ x in Set.Ioi (2:ℝ),
    4*Real.pi*x^2*((d.static j).S x).1 0 0) atTop (𝓝 v)
end Late

end BH
end QG.ScalarModel
