import QG.ScalarModel.BlackHoles.SpatialGuard

/-! Closed regular form on the first number block. See `sp:IV:tree:eq:core`,
`sp:IV:stress:eq:opr` and `sp:IV:stress:eq:counter`. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

structure Plateau where
  edge : ℕ → ℝ
  taper : ℕ → ℝ → ℝ
  slow : subpower atTop r edge 0
  smooth : ∀ j, 0 < edge j ∧ step (taper j) (edge j) (2*edge j)

def Plateau.window {H : Hilbert} (b : Plateau) (D : Spectrum H) (j : ℕ) (scale : ℝ) :=
  D.bounded fun u => ↑(1-b.taper j (u/scale))

def bothSides {H : Hilbert} (T B : Op H) :=
  ∃ M : Op H, IsSelfAdjoint M ∧ B = T*M*T

structure Windows (b : Guard.Cut x s J) where
  activeEnergy : ℕ → Spectrum x.H
  low : ∀ j, diagonal x (activeEnergy j)
    (fun _ k _ => sumEnergy c k (scaledEdge (s.band j) (r j)))
  energy : Plateau
  counts : Plateau
  fit : ℕ → Spectrum x.H
  correction : ℕ → Op x.H
  Z : ℕ → Op x.H
  main : ∀ j ≥ s.floor,
    let T := energy.window (activeEnergy j) j 1
    (∃ A, (fit j).operator = everywhere A ∧ bothSides T A) ∧
      bothSides T (correction j)
  small : subpower atTop r (fun j => ‖correction j‖) 0
  fraction : ∀ j, IsSelfAdjoint (Z j) ∧
    (s.floor ≤ j → bothSides (counts.window x.F.number j (r j)^2) (Z j))
  clip : ℕ → ℝ → ℝ
  bounded : ∀ j ≥ s.floor, (∀ m : ℕ, ContDiff ℝ m (clip j)) ∧
    (∀ t, clip j t ∈ Set.Icc (b.w (r j))⁻¹ (min 512 (b.w (r j)))) ∧
    ∀ t ∈ Set.Icc (2/b.w (r j)) (min 128 (b.w (r j)/2)), clip j t = t
  ξ : ℝ → ℝ
  wide : (∀ m : ℕ, ContDiff ℝ m ξ) ∧ tsupport ξ ⊆ Set.Ioo (1/4) 4 ∧
    ∀ t ∈ Set.Icc (1/2:ℝ) 2, ∀ᶠ u in 𝓝 t, ξ u = 1

variable {b : Guard.Cut x s J} (h : Windows b)

def freeWindow (x : Realized c) (χ : ℝ → ℝ) :=
  x.F.energy.bounded (fun t => ↑(χ (t/c.mass)))

def corrected (j : ℕ) (v : x.H.E) :=
  let f := freeWindow x (s.χ j) v
  let g := freeWindow x (fun t => h.ξ (t/r j)) v
  r j * (ev f ((h.fit j).bounded fun t => ↑(h.clip j t))).re -
    (ev g (h.correction j)).re / r j

def core (x : Realized c) (v : x.H.E) := ∃ N : ℕ, x.F.energy.P (Set.Iic N) v = v

def freePrice (x : Realized c) (v : x.H.E) := rawMean x.F.energy v / c.mass

/-- Core equality of quadratic forms and closure in the form graph.
The first projection acts outside both terms, the spatial test acts
inside the two smooth guards. The complement has energy zero. -/
def compressedForm (P G : Op x.H) (C : Spectrum x.H) :=
  C.nonnegative ∧ C.P {0} * (1-P) = 1-P ∧
    (∀ B, MeasurableSet B → Commute P (C.P B)) ∧
    (∀ v, core x v →
      let p := P v
      let y := G (b.guardOp p)
      let l := freeWindow x s.lowχ y
      p ∈ x.F.energy.root.domain ∧ y ∈ x.F.energy.root.domain ∧ v ∈ C.root.domain ∧
      HasSum (fun j => if s.floor ≤ j then corrected h j y else 0)
        (rawMean C v - freePrice x p + freePrice x y - freePrice x l)) ∧
    ∀ v : C.root.domain, ∃ u : ℕ → C.root.domain,
      (∀ i, core x (u i)) ∧ Tendsto (fun i => (u i : x.H.E)) atTop (𝓝 (v : x.H.E)) ∧
        Tendsto (fun i => C.root (u i)) atTop (𝓝 (C.root v))

structure Compression (x : Realized c) (J : ℝ) (s : Schedule) where
  C : Spectrum x.H
  P : Op x.H
  guard : Guard.Cut x s J
  projected : Guard.first guard P
  G : Op x.H
  spatial : Guard.localizer guard G
  windows : Windows guard
  form : compressedForm windows P G C

def Compression.Z (d : Compression x J s) := d.windows.Z

theorem twoCompressions (d : Compression x J s) (j : ℕ) (hj : s.floor ≤ j) :
    let T := d.windows.energy.window (d.windows.activeEnergy j) j 1
    (∃ A, (d.windows.fit j).operator = everywhere A ∧ bothSides T A) ∧
    bothSides T (d.windows.correction j) := d.windows.main j hj

end BH

end QG.ScalarModel
