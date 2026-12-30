import QG.ScalarModel.BlackHoles.RegularCalibration

/-! Volume IV · Positive two-resolution analysis at the actual clock displacement.
Orthogonal failure labels and retained data. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

/-- j, c, original fraction centre, origin shift, spatial centre,
nonempty residual system, incident annulus in vacuum. -/
abbrev Tag := ℕ × ℝ × ℝ × ℝ × Space3 × Bool × Bool
def total (l : Tag) := l.2.1
def prompt (l : Tag) := min l.2.2.1 (1/16)
def shift (l : Tag) := l.2.2.2.1
def centre (l : Tag) := l.2.2.2.2.1
def selected (l : Tag) : Prop := l.2.2.2.2.2 = (true,true)
def M (l : Tag) := total l * (1-prompt l)
def K (l : Tag) := Real.sqrt (r l.1)
def age (l : Tag) (t : ℝ) := (t-shift l)/M l
def last (l : Tag) := 200*(M l)^2

def tent (x : ℝ) :=
  Real.sqrt ((∫ u, max (1-|x-u|) 0 * baseBump (4*u))/(∫ u, baseBump (4*u)))
def folded (w u z : ℝ) :=
  Real.sqrt (∑' i : ℤ,
    if min (max (i*w) 0) (1/8) = z then tent (u/w-i)^2 else 0)

variable (d : HighClock x f J)
def partition (b : ℝ) (Z : Spectrum x.H) :=
  ∀ v, HasSum (fun i => (d.s.χ i b)^2 • (d.data.Z i v))
    (Z.bounded (fun z => ↑(max (-2) (min 2 z))) v) ∧ Z.P (Set.Icc (-2) 2) = 1

def analyse (Z : ℝ → Spectrum x.H) (j : ℕ) (b z : ℝ) : Op x.H :=
  let U := d.data.C.bounded (forward 1 (uStar d.s b))
  let W := weight d.s j
  let A := d.data.C.bounded (fun u => ↑(tent ((u-b)/W)))
  U.adjoint * (Z b).bounded (fun u => ↑(folded (d.s.ζ j) u z)) * U * A * bandProject d.data j

def LineFibre (j : ℕ) (v : (d.H j).E) (y : ℝ → x.H.E) : Prop :=
  MemLp y 2 volume ∧ ∀ u a,
    ⟪(d.join j).pair u a,v⟫_ℂ = ∫ t, conj (d.line.Y a t)*⟪u,y t⟫_ℂ

def analysed (Z : ℝ → Spectrum x.H) (j : ℕ) (b z : ℝ) (y : ℝ → x.H.E) (u : ℝ) :=
  let speed := clockSpeed d.s j
  Real.sqrt speed • (analyse d Z j b z
    (d.data.C.bounded (forward 1 (-u)) (y (speed*u))))

def blockVector (j : ℕ) (v : x.H.E) :=
  (d.put j).toContinuousLinearMap.adjoint ((f.regular.trans f.particle).symm v)

def resolves (Z : ℝ → Spectrum x.H) (t : ℝ) (v : x.H.E) (μ : Measure Tag) :=
  IsFiniteMeasure μ ∧ μ.real Set.univ ≤ ‖v‖^2 ∧
  (∀ᵐ l ∂μ, d.s.floor ≤ l.1 ∧ 0 < total l ∧
    (∃ k : ℤ, total l = k*weight d.s l.1) ∧
    (∃ n : ℕ, l.2.2.1 = n*d.s.ζ l.1 ∧ l.2.2.1 ≤ 1/8)) ∧
  ∀ j ≥ d.s.floor, ∃ y, LineFibre d j (blockVector d j v) y ∧
    ∀ b > (0:ℝ), (∃ k : ℤ, b = k*weight d.s j) →
      ∀ z, (∃ n : ℕ, z = n*d.s.ζ j ∧ z ≤ 1/8) → ∀ S : Set ℝ, MeasurableSet S →
        μ.real {l | l.1 = j ∧ total l = b ∧ l.2.2.1 = z ∧ shift l ∈ S} =
          ∫ u in {u | t-u ∈ S ∧ 3*Δ d.s j < clockSpeed d.s j*u}, ‖analysed d Z j b z y u‖^2

def conversion (a : ℝ) (j : Fin 4) (X n : Space3) (f : Wave) (k : ℝ) :=
  let h := a + a/4*((j.val:ℝ)+k/(1+k))
  Real.sqrt (a/4)/(1+k)*cis (h*⟪X,n⟫_ℝ)*f h

def FreePlateau (a : Pair J) :=
  ∀ᶠ R in atTop, ∀ j, active R j → ∀ i, ∀ t ∈ Set.Icc (r j*d.s.h j/4) (14*r j*d.s.h j),
    let A := (a.ref i).evolution
    let y := A.y (A.launch 8+t/R)
    ∀ k, (d.s.χ k R ≠ 0 ∨ active R k) → 2*r k*d.s.Λ k < R*e₀ y

def delay (a : Pair J) (i : Bool) (R u : ℝ) :=
  let A := (a.ref i).evolution
  ∫ t in (0:ℝ)..activation d.s R,
    1-∑' k, d.s.χ k u ^ 2 * d.s.q (R*e₀ (A.y (A.launch 8+t/R))/(r k*d.s.Λ k))

def sixLength (a : Pair J) (i : Bool) (R u : ℝ) :=
  let A := (a.ref i).evolution
  let D := A.D (A.launch 8+(delay d a i R u + uStar d.s u)/R)
  1-surfaceMass D (sSup (outer D 6))

structure Analysis (w : Field x) (a : Pair J) (d : HighClock x f J) where
  Z : ℝ → Spectrum x.H
  law : ∀ b, partition d b (Z b)
  μ : ℝ → x.H.E → Measure Tag
  actualLaw : ∀ t v, resolves d Z t v (μ t v)
  center : Bool → ℝ → ℝ
  trigger : FreePlateau d a
  fit : launchFits w d a
  active : subpower atTop id (activation d.s) 1
  origin : ∀ i, Tendsto (fun R => center i R/R) atTop (𝓝 1)
  cost : ∀ i, ∀ᶠ R in atTop,
    let v := f.placement.symm ((f.regular.trans f.particle).symm (pulse a w i R))
    center i R = rawMean d.data.C v

variable {d} (Y : Analysis w a d)
def weights (i : Bool) (R : ℝ) :=
  let t := activation d.s R
  Y.μ t (actual a w i R t)
def origin (i : Bool) (R : ℝ) := delay d a i R (Y.center i R)
def Zstar (i : Bool) (R : ℝ) := sixLength d a i R (Y.center i R)
def Mstar (i : Bool) (R : ℝ) := Y.center i R*(1-Zstar Y i R)

def Concentration := ∀ i,
  Tendsto (fun R => Mstar Y i R/R) atTop (𝓝 (mf a i)) ∧
  ∀ ε > (0:ℝ), rapid atTop id (fun R =>
    1-(weights Y i R).real {l | selected l ∧ active R l.1 ∧
      |shift l-origin Y i R| + |total l-Y.center i R| + ‖centre l‖ +
      R*|prompt l-Zstar Y i R| + |M l-Mstar Y i R| ≤ R^ε})

def expect (μ : Measure Tag) (f : Tag → ℝ) := ∫ l, if selected l then f l else 0 ∂μ

end BH
end QG.ScalarModel
