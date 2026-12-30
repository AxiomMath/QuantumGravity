import QG.ScalarModel.BlackHoles.Polarization

/-! Volume V · Constitutive bridge and signed material shell. Current and transverse
completion are fixed by conservation. -/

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

structure Shell (b : Radius) where
  x : ℝ
  η : ℝ
  data : 0 < η ∧ η < 0.002 ∧ x ∈ Set.Ioo 1.9694 1.9709 ∧
    ∃ P U : ℝ → ℝ, P 0=1 ∧ U 0=1 ∧ 2*U 1=P 1+P 1^(-7:ℤ) ∧ x=b.b*P 1^2 ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < P t ∧
      HasDerivWithinAt P (U t/(2*b.b)) (Set.Icc 0 1) t ∧
      HasDerivWithinAt U (-3*t^2/(2*b.b*P t^7)) (Set.Icc 0 1) t
  floor : ℝ
  positive : 0 < floor
  avg : ℝ → ℝ
  weight : smoothDensity avg (-0.002*floor) (0.002*floor) ∧ Function.Even avg
  x₀ : ℝ
  x₁ : ℝ
  inner : 1.98 < x₀ ∧ x₀ < x₁ ∧ x₁ < 2
  keep : ℝ → ℝ
  chip : step keep x₀ x₁
  β : ℝ → ℝ
  bridge : step β (1/3) (2/3)

variable {b : Radius} (j : Shell b)
def Φ (x : ℝ) := (∫ t in Set.Iic ((x-j.x)/j.η), baseBump t)/(∫ t, baseBump t)
def smoothMass (m : ℝ) := ∫ t, j.avg t * max m (j.floor+t)
def threshold := j.floor / (2*sSup ((fun x => Φ j x/x) '' Set.Ioi (0:ℝ)))

variable (D : Data F) (U : GeometryRead B i R)
def t₀ (R : ℝ) := Driven.loadTime R
def initialFlux (r : ℝ) :=
  let T := stressRead B.wave (labels B i R)
  (deriv U.ret (t₀ R) + ∫ a in Set.Ioi r,
    4*Real.pi*a^2*dv (T .density) (t₀ R,a))/(4*Real.pi*r^2)

def initial (p : Plane) : Plane :=
  let T := stressRead B.wave (labels B i R)
  let q := (t₀ R,p.2)
  let F := pressureF B.wave (labels B i R) U.ret q
  let b := U.B q
  (T .density q+(p.1-t₀ R)*dv (T .density) q,
   T .radial q+b*(1-b^2)/(U.N q*F^2)*(T .flux q-initialFlux U p.2))

def noncurrent (p : Plane) :=
  let z := j.β ((p.1-t₀ R)/R^2)
  let m := D.M p.1
  if 0 < m then
    j.keep (p.2/m) • ((1-z) • initial U p +
      (z*D.taper (m*Driven.bandwidth R)) • response D p)
  else 0

def Hpol (p : Plane) :=
  ∫ r in Set.Ioi p.2, 4*Real.pi*r^2*(noncurrent j D U (p.1,r)).1

def Msharp (p : Plane) :=
  let m := D.M p.1
  m + Hpol j D U p + (m+Hpol j D U (p.1,0))*(Φ j (p.2/smoothMass j m)-1)

def tilt (p : Plane) := D.S.b (p.2/smoothMass j (D.M p.1))
def sign (p : Plane) := 1-2*Msharp j D U p/p.2

def transverse (g : Base) (N : Radial) (T : Base) (p : Plane) :=
  let raised := fun y => (g y)⁻¹ * T y
  let divergence := ∑ l, part l (fun q => N q*q.2^2*raised q l 1) p
  (divergence/N p - p.2^2*contraction (fderiv ℝ g p (0,1)) (raised p*(g p)⁻¹)/2)/(2*p.2)

def complete (N : Radial) (p : Plane) : Stress :=
  let g := baseMetric N (sign j D U) (tilt j D)
  let M := Msharp j D U
  let a := fun p : Plane => 4*Real.pi*p.2^2
  let T := fun q => covariantBase (g q) (-dr M q/a q) (dv M q/a q) (noncurrent j D U q).2
  (T p, transverse g N T p)

def lapse (N : Radial) (p : Plane) :=
  let b := tilt j D p
  let f := sign j D U p
  let A := 4*Real.pi*p.2
  let M := Msharp j D U
  dr N p = A*N p*((noncurrent j D U p).2+(1-b^2)*dr M p/(A*p.2*f)) +
    b*(1-b^2)*dv M p/(p.2*f^2) - dv (tilt j D) p/f

def frozen (u : ℝ) (power : ℝ) (r : ℝ) :=
  let g := vacMetric (D.M u) D.S.b
  let T := fun p : Plane => let A := noncurrent j D U (u,p.2)
                            covariantBase (g p) A.1 (-power/(4*Real.pi*p.2^2)) A.2
  (T (0,r),transverse g (fun _ => 1) T (0,r))

structure Mean (j : Shell b) (D : Data F) (U : GeometryRead B i R) where
  N : Radial
  solution : ∀ t ≥ t₀ R,
    Tendsto (fun a => N (t,a)) atTop (𝓝 1) ∧
    (∀ᶠ a in 𝓝[>] (0:ℝ), Msharp j D U (t,a) = 0 ∧ N (t,a) = N (t,0)) ∧
    ∀ a > (0:ℝ), let p := (t,a)
                 0 < N p ∧ lapse j D U N p ∧
                   einstein (baseMetric N (sign j D U) (tilt j D)) Prod.snd p = complete j D U N p
  join : D.M (t₀ R) = U.ret (t₀ R) ∧ deriv D.M (t₀ R) = deriv U.ret (t₀ R) ∧
    ∀ a ≥ j.x₁*U.ret (t₀ R),
      let p := (t₀ R,a)
      let old := massAt B.wave (labels B i R) U.ret
      N p = U.N p ∧ tilt j D p = U.B p ∧ Msharp j D U p = old p ∧
      dv (Msharp j D U) p = dv old p
end Late

end BH
end QG.ScalarModel
