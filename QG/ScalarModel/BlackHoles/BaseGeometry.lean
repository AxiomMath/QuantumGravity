import QG.ScalarModel.BlackHoles.MassLabels

/-! Volume IV · Two-dimensional geometry with sphere radius as a variable in the action. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}

abbrev Idx := Fin 2
abbrev Base := Plane → Block2
abbrev Stress := Block2 × ℝ

def planeUnit (i : Idx) : Plane := if i = 0 then (1,0) else (0,1)
def asPlane (x : Duo) : Plane := (x 0,x 1)
def asDuo (x : Plane) : Duo := ![x.1,x.2]
def part (i : Idx) (f : Radial) (p : Plane) := fderiv ℝ f p (planeUnit i)
def contraction (A B : Block2) := ∑ i, ∑ j, A i j*B i j
def sqLength (g : Block2) (v : Plane) := dot2 (asDuo v) (g.mulVec (asDuo v))
def density (g : Base) (p : Plane) := Real.sqrt |(g p).det|

def Γ₂ (g : Base) (p : Plane) (i j k : Idx) :=
  (∑ l, (g p)⁻¹ i l * (part j (fun q => g q l k) p +
    part k (fun q => g q l j) p - part l (fun q => g q j k) p))/2

def R₂ (g : Base) (p : Plane) :=
  (2/(g p).det) * ∑ m, g p 0 m *
    (dv (fun q => Γ₂ g q m 1 1) p - dr (fun q => Γ₂ g q m 0 1) p +
    ∑ k, (Γ₂ g p m 0 k*Γ₂ g p k 1 1-Γ₂ g p m 1 k*Γ₂ g p k 0 1))

def raised (g : Base) (r : Radial) (p : Plane) : Duo :=
  ((g p)⁻¹).mulVec (fun i => part i r p)
def F₂ (g : Base) (r : Radial) (p : Plane) := ∑ i, raised g r p i * part i r p
def Hess (g : Base) (r : Radial) (p : Plane) : Block2 :=
  Matrix.of fun i j => part i (part j r) p - ∑ l, Γ₂ g p l i j * part l r p

def laplace (g : Base) (r : Radial) (p : Plane) := contraction (g p)⁻¹ (Hess g r p)
def einstein (g : Base) (r : Radial) (p : Plane) : Stress :=
  let h := Hess g r p
  let l := laplace g r p
  let a := r p
  ((8*Real.pi)⁻¹ • (((2*l/a)+(F₂ g r p-1)/a^2) • g p - (2/a) • h),
    (l/a - R₂ g p/2)/(8*Real.pi))

def baseMetric (N F b : Radial) : Base := fun p =>
  !![-(N p)^2*F p, N p*b p; N p*b p, (1-(b p)^2)/F p]
def staticMetric : Base := fun p =>
  !![-(1-2/p.2), 0; 0, (1-2/p.2)⁻¹]

def eTerm (s : Species) (l : ℕ) (F : ℝ) :=
  let a := (l:ℝ)*(l+1)
  let b := (a-2)/2
  let u := (1-F)/2
  match s with
  | .scalar => a
  | .odd => a-6*u
  | .polar => 2*(b^2*(b+1)+3*b^2*u+9*b*u^2+9*u^3)/(b+3*u)^2

def potential (ζ : ℝ → ℝ) (s : Species) (l : ℕ) (g : Base) (r : Radial) (p : Plane) :=
  let F := F₂ g r p
  ζ F*(eTerm s l F / (r p)^2 +
    if s = .scalar then laplace g r p/r p else 0)

def jacobi (ζ : ℝ → ℝ) (s : Species) (l : ℕ) (g : Base) (r : Radial) (h : Radial)
    (U : Set Plane) (A : Base) (B : Radial) :=
  ∀ V : Base, ∀ u : Radial,
    (∀ j : ℕ, ContDiff ℝ j V ∧ ContDiff ℝ j u) →
    HasCompactSupport V → HasCompactSupport u → tsupport V ∪ tsupport u ⊆ U →
    (∀ p, (V p).IsSymm) →
    (∫ p in U, (contraction (A p) (V p) + B p*u p)*density g p) =
      ∫ p in U, h p*density g p*
        deriv (fun t : ℝ => potential ζ s l (g+t • V) (r+t • u) p) 0

def geodesic₂ (g : Base) (u : ℝ → Plane) :=
  ∀ t ∈ Set.Icc (0:ℝ) 1,
    let v := asDuo (deriv u t)
    HasDerivAt (deriv u) (asPlane fun i => -∑ j, ∑ k, Γ₂ g (u t) i j k*v j*v k) t

def world (g : Base) (U : Set Plane) (p q : Plane) (σ : ℝ) :=
  ∃ u : ℝ → Plane, u 0 = p ∧ u 1 = q ∧ geodesic₂ g u ∧
    Set.MapsTo u (Set.Icc 0 1) U ∧ 2*σ = sqLength (g p) (deriv u 0)

def chartMetric (g : Base) (f : Plane → Plane) : Base :=
  fun p => let D := Matrix.of fun i j => asDuo (fderiv ℝ f p (planeUnit j)) i
           D.transpose * g (f p) * D

abbrev Kernel := Plane → Plane → ℝ
def mixed (D : Kernel) (p : Plane) : Block2 :=
  Matrix.of fun i j => part i (fun q => part j (D q) p) p

def transportStress (g : Base) (f : Plane → Plane) (S : Plane → Stress) (p : Plane) : Stress :=
  let h := (S (f p)).1
  let A := chartMetric (fun _ => h) f p
  let B := (chartMetric g f p)⁻¹
  (B * A,(S (f p)).2)

end BH
end QG.ScalarModel
