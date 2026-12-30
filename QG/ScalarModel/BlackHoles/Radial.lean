import QG.ScalarModel.BlackHoles.Access
import QG.ScalarModel.FaceInverse

/-! Volume IV · Unit action, complete incoming profile, characteristic equations and signed
maximal graphs. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}

def units : Constants := ⟨1,1,by norm_num,by norm_num⟩

def length (c : Constants) (R : ℝ) := R*c.length
def mass (c : Constants) (R : ℝ) := length c R/c.G
def quantum (c : Constants) (R : ℝ) := c.hbar/length c R

structure Shape where
  P : ℝ → ℝ
  smooth : ∀ j : ℕ, ContDiff ℝ j P
  support : tsupport P ⊆ Set.Ioo 0 1
  cancel : (∫ v, P v) = 0
  flux : (∫ v, (deriv P v)^2) = 1

def CompactShapes (D : Set Shape) :=
  ∃ a > (0:ℝ), (∀ P ∈ D, tsupport P.P ⊆ Set.Icc a (1-a)) ∧
    ∀ j : ℕ, ∃ B : ℝ, ∀ P ∈ D, ∀ t, |iteratedDeriv j P.P t| ≤ B

def incoming (P : Shape) (δ v : ℝ) := Real.sqrt δ * P.P (v/δ)
def incomingMass (P : Shape) (δ v : ℝ) := ∫ y in Set.Iic v, deriv (incoming P δ) y ^ 2

abbrev Plane := ℝ × ℝ
abbrev Radial := Plane → ℝ
def dv (Q : Radial) (p : Plane) := fderiv ℝ Q p (1,0)
def dr (Q : Radial) (p : Plane) := fderiv ℝ Q p (0,1)
def speed (B m : Radial) (p : Plane) := B p*(1-2*m p/p.2)/2
def transport (B m Q : Radial) (p : Plane) := dv Q p + speed B m p * dr Q p
def lField (Q : Radial) (p : Plane) := dr Q p - Q p/p.2

def exterior (P : Shape) (δ : ℝ) (B m Q : Radial) (p : Plane) :=
  let L := fun y => lField Q (p.1,y)
  let J := Set.Ioi p.2
  IntegrableOn (fun y => dr Q (p.1,y)) J ∧
  IntegrableOn (fun y => L y ^ 2/y) J ∧ IntegrableOn (fun y => B (p.1,y)*L y^2) J ∧
  Q p = incoming P δ p.1 - (∫ y in J, dr Q (p.1,y)) ∧
  B p = Real.exp (-(∫ y in J, L y^2/y)) ∧
  B p*m p = incomingMass P δ p.1 - (∫ y in J, B (p.1,y)*L y^2)/2 ∧
  transport B m (dr Q) p = -B p*m p*L p.2/p.2^2

structure Geometry (P : Shape) (δ : ℝ) where
  width : 0 < δ
  patch : Set Plane
  B : Radial
  m : Radial
  Q : Radial
  past : ∀ v r, v ≤ 0 → 0 < r → (v,r) ∈ patch ∧ B (v,r) = 1 ∧ m (v,r) = 0 ∧ Q (v,r) = 0
  smooth : IsOpen patch ∧ ∀ j : ℕ, ContDiffOn ℝ j B patch ∧ ContDiffOn ℝ j m patch ∧
    ContDiffOn ℝ j Q patch
  equations : ∀ p ∈ patch, 0 < p.2 ∧ 0 < B p ∧ (∀ r ≥ p.2, (p.1,r) ∈ patch) ∧
    exterior P δ B m Q p

variable {P : Shape} {δ : ℝ} (g : Geometry P δ)
def metric2 (p v u : Plane) :=
  g.B p*(v.1*u.2 + v.2*u.1 - 2*speed g.B g.m p*v.1*u.1)
def φ (p : Plane) := g.Q p/(Real.sqrt (4*Real.pi)*p.2)

def normalRate (p e n e' : Plane) :=
  let d := fun v u w => fderiv ℝ (fun y => metric2 g y u w) p v
  metric2 g p n e' + d e e n - d n e e / 2

/-- Isotropic radius is the independent variable. The proper outward
derivative of r can have either sign. The trace equation is in the
two-dimensional quotient plus the two spherical principal curvatures. -/
structure Surface (g : Geometry P δ) where
  s : ℝ
  joinR : ℝ
  τ : ℝ
  vr : ℝ → Plane
  e : ℝ → Plane
  n : ℝ → Plane
  core : 0 < s ∧ 0 < joinR ∧ ∀ ρ ∈ Set.Icc 0 joinR, vr ρ = (s*ρ/joinR-s,s*ρ/joinR)
  regular : ∀ j : ℕ, ContDiffOn ℝ j vr (Set.Ioi 0) ∧ ContDiffOn ℝ j n (Set.Ioi 0) ∧
    ContDiffOn ℝ j e (Set.Ioi 0)
  conditions : ∀ ρ > 0, let p := vr ρ
    p ∈ g.patch ∧ metric2 g p (e ρ) (e ρ) = 1 ∧ metric2 g p (n ρ) (n ρ) = -1 ∧
    metric2 g p (e ρ) (n ρ) = 0 ∧ 0 < (n ρ).1 ∧ 0 < (e ρ).1 ∧
    deriv vr ρ = (p.2/ρ) • e ρ ∧
    normalRate g p (e ρ) (n ρ) ((ρ/p.2) • deriv e ρ) = 2*(n ρ).2/p.2
  endRadius : Tendsto (fun ρ => ρ/(vr ρ).2) atTop (𝓝 1)
  endDate : Tendsto (fun ρ => (vr ρ).1-(vr ρ).2-2*Real.log ((vr ρ).2/2)) atTop (𝓝 τ)

variable {g} (D : Surface g)
def numerator (plus : Bool) (ρ : ℝ) :=
  (D.n ρ).2 + (if plus then 1 else -1)*(D.e ρ).2

def expansion (plus : Bool) (ρ : ℝ) := 2*numerator D plus ρ/(D.vr ρ).2

def hawkingMass (area productIntegral : ℝ) :=
  Real.sqrt (area/(16*Real.pi)) * (1+productIntegral/(16*Real.pi))

def surfaceMass (ρ : ℝ) :=
  let a := 4*Real.pi*(D.vr ρ).2^2
  hawkingMass a (a*expansion D true ρ*expansion D false ρ)

def conf (ρ : ℝ) :=
  Real.sqrt (if ρ = 0 then D.s/D.joinR else (D.vr ρ).2/ρ)

def coercive (φ : Function3) (d : ℝ) :=
  0 < d ∧ ∀ u : Function3, (∀ n : ℕ, ContDiff ℝ n u) → HasCompactSupport u →
    let norm := ∫ r, ∑ i, partialD u i r ^ 2
    d*norm ≤ norm - Real.pi*(∫ r, u r^2*∑ i, partialD φ i r ^ 2)

def conformal (y : Amp) (a : Aux) (ψ : Function3) : Prop :=
  let A := fun r => (ψ r)^4 • spatialMomentum units y a r
  let f := position y sc
  let p := velocity y sc
  (∀ r, (A r).trace = 0 ∧ (∀ i, (∑ j, partialD (fun z => A z i j) j r) =
      p r * partialD f i r / 2) ∧
    -grad2 ψ r = Real.pi * (∑ i, partialD f i r ^ 2) * ψ r +
      (Real.pi*p r^2 + 32*Real.pi^2*dot3 (A r) (A r))*ψ r^(-7:ℤ)) ∧
  Integrable (grad2 ψ) ∧ -(∫ r, grad2 ψ r)/(2*Real.pi) = 1 ∧
  Tendsto A (Bornology.cobounded _) (𝓝 0) ∧ Tendsto ψ (Bornology.cobounded _) (𝓝 1)

def decay (y : Amp) (j : ℕ) (B : ℝ) :=
  ∀ r a, (a : List Axis).length = j →
    |spatialDerivative (position y sc) a r| * bracket r ^ (3+j) +
    |spatialDerivative (velocity y sc) a r| * bracket r ^ (4+j) ≤ B

def represents (y : Amp) (a : Aux) : Prop :=
  let ψ := fun r : Space3 => conf D ‖r‖
  ScalarOnly y ∧ SmoothEnergy y ∧ Amplitude (toAmp units y) ∧
    (∀ r, a.1.1 r = ψ r ^ 4 - 1 ∧ position y sc r = φ g (D.vr ‖r‖) ∧
      velocity y sc r = ψ r ^ 6 * fderiv ℝ (φ g) (D.vr ‖r‖) (D.n ‖r‖)) ∧
    conformal y a ψ ∧ Stationary units y 0 a ∧ MemLp (ψ - 1) 6 volume

end BH
end QG.ScalarModel
