import QG.ScalarModel.BlackHoles.RegularCollapse

/-! Volume IV · Actual joint vacuum-assisted quadrature law and bounded regression at the
two crossings. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {P : Shape} {δ : ℝ} {g : Geometry P δ}

abbrev SphereValues := Fin 8 → ℝ
def snapshot (D : Surface g) (y : Amp) (a : Aux) (ρ : ℝ) : SphereValues :=
  let r := ρ • axis 2
  ![numerator D true ρ, numerator D false ρ, (D.vr ρ).2, position y sc r,
    velocity y sc r, 1+a.2.1 r, a.2.2 2 r, surfaceMass D ρ]

def spatialRead (y : Amp) (a : Aux) (ρ : ℝ) : SphereValues :=
  let r := ρ • axis 2
  let h := fun u => 1+a.1.1 (u • axis 2)
  let areaR := fun u => u*Real.sqrt (h u)
  let e := deriv areaR ρ / Real.sqrt (h ρ)
  let p := spatialMomentum units y a r
  let n := areaR ρ * units.gamma * (p 0 0 - p.trace / 2) / Real.sqrt (h ρ)
  ![n+e, n-e, areaR ρ, position y sc r, velocity y sc r, 1+a.2.1 r, a.2.2 2 r,
    areaR ρ * (1+n^2-e^2)/2]

def isotropic (y : Amp) :=
  ScalarOnly y ∧ ∀ r s, ‖r‖ = ‖s‖ →
    position y sc r = position y sc s ∧ velocity y sc r = velocity y sc s

abbrev Readings (n : ℕ) := Fin n → ℝ

structure Counter (n : ℕ) where
  test : Fin n → Amp
  shape : ∀ i, Annular (test i)
  right : Fin n → Amp
  inverse : ∀ i, SmoothEnergy (right i) ∧ isotropic (right i)
  estimate : Readings n → SphereValues
  extension : (∃ C, ∀ u, ‖estimate u‖ ≤ C) ∧ ∃ C, LipschitzWith C estimate

variable {n : ℕ}
def Counter.classical (b : Counter n) (y : Amp) := fun i => ell units (b.test i) y
def Counter.fit (b : Counter n) (y : Amp) (ρ h : ℝ) (q : SphereValues) :=
  let f := fun u : Readings n => ∑ i, u i • b.right i
  xNorm 6 (f (b.classical y)-y) ≤ h ∧ ‖b.estimate (b.classical y)-q‖ ≤ h ∧
    ∀ᶠ u in 𝓝 (b.classical y), ∃ a, Stationary units (f u) 0 a ∧
      0 < 1 + a.1.1 (ρ • axis 2) ∧ b.estimate u = spatialRead (f u) a ρ

def JointRead (w : Field x) (R : ℝ) (v : x.H.E) (b : Counter n)
    (μ : Measure (Readings n)) :=
  IsProbabilityMeasure μ ∧ ∀ u : Readings n,
    let g := R⁻¹ • (∑ i, u i • b.test i)
    (∫ r, cis (∑ j, u j * r j) ∂μ) =
      (Real.exp (-(normAmp g)^2/2):ℂ) * ev v (unitaryOp (w.W (dilate (length c R) g)))

def signs (late : Bool) (v : SphereValues) :=
  v 1 < 0 ∧ (if late then v 0 < 0 else 0 < v 0)

variable {J C : ℝ} (a : Reference P δ J C)
def crossTime (A : ℝ) (late : Bool) := a.evolution.launch (if late then 3/2 else A)

def sphere (D : Surface g) (ρ C : ℝ) (late : Bool) :=
  0 < ρ ∧ (D.vr ρ).1 = δ ∧ surfaceMass D ρ = g.m (D.vr ρ) ∧
    (late → |numerator D true ρ + 1/3| + |numerator D false ρ + 1| ≤ C*δ)

def readsAt (w : Field x) (A B h ε : ℝ) (late : Bool) :=
  let t := crossTime a A late
  let D := a.evolution.D t
  let y := a.evolution.y t
  ∃ ρ, sphere D ρ C late ∧
    let q := snapshot D y (a.evolution.a t) ρ
    signs late q ∧ ∃ n, ∃ b : Counter n, b.fit y ρ h q ∧
      ∀ R ≥ B, ∃ μ, JointRead w R (atEnd a w R A t) b μ ∧
        μ.real {r | signs late (b.estimate r)} ≥ 1-h ∧
        (∫⁻ r, ENNReal.ofReal (‖b.estimate r - q‖^2) ∂μ) ≤ ENNReal.ofReal ((h+R^(-1+ε))^2)

def Trapping (w : Field x) (D : Set Shape) (δ J C : ℝ)
    (r : ∀ P ∈ D, Reference P δ J C) :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 4 →
    (∀ P h, ∀ A ∈ K, ∀ R > 0, conserved (r P h) w R A) ∧
    ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ B > (0:ℝ),
      ∀ P hP, ∀ A ∈ K, ∀ late, readsAt (r P hP) w A B h ε late

end BH
end QG.ScalarModel
