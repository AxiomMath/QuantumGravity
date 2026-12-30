import QG.ScalarModel.BlackHoles.BaseGeometry

/-! Volume IV · Euclidean finite parts and null point splitting with variations in metric
and area radius. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}

abbrev Heat := ℝ → Four → Four → ℝ
def euclidean : Metric4 := fun p =>
  let r := ‖p.2‖
  let f := 1-2/r
  let h := Matrix.of fun i j => kr i j + (f⁻¹-1)*p.2 i*p.2 j/r^2
  Matrix.of (Fin.cases (Fin.cases f fun _ => 0) fun i => Fin.cases 0 (h i))

def openPart : Set Four := {p | 2 < ‖p.2‖}
def fundamental (circle : Bool) (K : Heat) :=
  let period := 8*Real.pi
  (∀ t > 0, ∀ x ∈ openPart, (∀ y ∈ openPart, 0 ≤ K t x y ∧ K t x y = K t y x ∧
      (circle → K t (x.1+period,x.2) y = K t x y) ∧
      HasDerivAt (fun u => K u x y) (box euclidean (K t x) y) t) ∧
      ∀ j : ℕ, ContDiffOn ℝ j (K t x) openPart) ∧
  ∀ x ∈ openPart, ∀ f : Function4, HasCompactSupport f → tsupport f ⊆ openPart →
    Continuous f → Tendsto (fun t => ∫ y in openPart, K t x y * f y) (𝓝[>] (0:ℝ))
      (𝓝 (if circle then ∑' j : ℤ, f (x.1+j*period,x.2) else f x))

/-- Minimal positive heat kernel, i.e. the Friedrichs realization. The
periodic tests use the periodized source on the time cover. -/
def friedrichs (circle : Bool) (K : Heat) :=
  fundamental circle K ∧ ∀ Q, fundamental circle Q → ∀ t > 0,
    ∀ x ∈ openPart, ∀ y ∈ openPart, K t x y ≤ Q t x y

def finitePart (f : ℝ → ℝ) (d : ℝ) :=
  ∃ a b c : ℝ, Tendsto (fun u => f u - a/u^2 - b/u - c*Real.log u)
    (𝓝[>] (0:ℝ)) (𝓝 d)

def heatStress (K : Heat) (ε : ℝ) (x : Four) : Tensor :=
  let G := fun y z => ∫ s in Set.Ici ε, K s y z
  let T := Matrix.of fun i j => d4 (fun y => d4 (G y) j x) i x
  T + ((K ε x x - contract (euclidean x)⁻¹ T)/2) • euclidean x

def reference (circle : Bool) (S : ℝ → Stress) :=
  ∃ K, friedrichs circle K ∧
    (∀ ε > 0, ∀ p ∈ openPart, ∀ q ∈ openPart, IntegrableOn (fun t => K t p q) (Set.Ici ε)) ∧
    ∀ r > 2, let p := ((0:ℝ),r • axis 0)
             let f := fun ε => (euclidean p)⁻¹ * heatStress K ε p
             (∀ i j : Idx, finitePart (fun ε => f ε i.castSucc.castSucc j.castSucc.castSucc)
               ((S r).1 i j)) ∧ finitePart (fun ε => f ε 2 2) (S r).2

def Hadamard (g : Base) (r E : Radial) (W D : Kernel) (U : Set Plane) :=
  (∀ j : ℕ, ContDiffOn ℝ j (Function.uncurry D) (U ×ˢ U)) ∧
  ∀ p ∈ U, ∃ (N : Set Plane) (f : Plane → Plane) (Ω : Radial) (R : Kernel),
    IsOpen N ∧ Set.MapsTo f N U ∧ p ∈ f '' N ∧
    (∀ n : ℕ, ContDiffOn ℝ n f N) ∧
    ∀ u ∈ N, 0 < Ω u ∧ chartMetric g f u = !![0,-(Ω u)^2/2; -(Ω u)^2/2,0] ∧
      ∀ v ∈ N, Set.uIcc u.1 v.1 ×ˢ Set.uIcc u.2 v.2 ⊆ N ∧
        R u v = 1-(∫ a in v.1..u.1, ∫ b in v.2..u.2, Ω (a,b)^2*
          E (f (a,b))*R (a,b) v)/4 ∧
        ∃ σ, world g (f '' N) (f u) (f v) σ ∧
          (σ ≠ 0 → D (f u) (f v) = W (f u) (f v) +
            R u v/(4*Real.pi)*Real.log (|2*σ|/(r (f u)*r (f v))))

def wavePressure (ζ : ℝ → ℝ) (s : Species) (l : ℕ)
    (g : Base) (r : Radial) (U : Set Plane) (W : Kernel) (S : Plane → Stress) :=
  let E := potential ζ s l g r
  ∀ p ∈ U, ∃ N ∈ 𝓝 p, N ⊆ U ∧ IsOpen N ∧
    ∃ (D : Kernel) (A : Base) (B : Radial),
      Hadamard g r E W D N ∧ jacobi ζ s l g r (fun q => D q q) N A B ∧
      (∀ j : ℕ, ContDiffOn ℝ j A N ∧ ContDiffOn ℝ j B N) ∧
      let C := (2*E p-R₂ g p/3)/(4*Real.pi)
      let h := (g p)⁻¹
      let q := h * mixed D p * h - ((contraction h (mixed D p)+E p*D p p)/2) • h -
        A p - (C/4) • h
      let Y := -r p * B p/4 + E p/(8*Real.pi)
      S p = (((2*l:ℝ)+1)/(4*Real.pi*r p^2)) • (q * g p,Y)

/-- Static zero-current correction specified by its two diagonal entries.
The derivatives are with respect to F even on a moving metric. -/
structure Correction where
  C : ℝ → ℝ
  D : ℝ → ℝ
  smooth : ∀ j : ℕ, ContDiff ℝ j C ∧ ContDiff ℝ j D
  cutoff : ∀ᶠ u in 𝓝 (1:ℝ), C u = 0 ∧ D u = 0

def calibrateZ (Z : ℝ → Stress) (h : Correction) :=
  let a := fun u => 2/(1-u)
  let X := fun u => 4*Real.pi*a u^4*(Z (a u)).1 0 0
  let Y := fun u => 2*Real.pi*a u^4*((Z (a u)).1 0 0-(Z (a u)).1 1 1)/u
  ∀ F ∈ Set.Ioo (0:ℝ) 1,
    h.C F = -(∫ v in F..1, Y v) ∧ h.D F = (∫ v in F..1, X v-h.C v)/(1-F)

def continued (h : Correction) (g : Base) (r : Radial) (p : Plane) : Stress :=
  let f := F₂ g r p
  let a := r p
  let C := deriv h.C f
  let D := deriv h.D f
  let P := h.C f + h.D f
  let H := (g p)⁻¹ * Hess g r p
  let u := raised g r p
  let Q := P • (1 : Block2) - (2*C) • (Matrix.of fun i j => u i*part j r p) +
    (2*a*D) • (H-H.trace • (1 : Block2))
  let ω := -P+2*f*C-a*iteratedDeriv 2 h.C f*(∑ i, u i*part i (F₂ g r) p) +
    a*(D-C)*H.trace-2*a^2*iteratedDeriv 2 h.D f*H.det+a^2*D*R₂ g p/2
  (4*Real.pi*a^4)⁻¹ • (Q,ω)

end BH
end QG.ScalarModel
