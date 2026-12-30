import QG.ScalarModel.BlackHoles.Incident

/-! Volume V · Marker sections, filling, restrictions of both copies and the assignment on
the full complement. -/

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

namespace Body

def boseScale (b : ℝ) := (3*(4*Real.pi*b^3/3)*Real.pi^2/30)^((1:ℝ)/4)

structure Calibration (r : Radius) where
  κ : ℝ
  χ : ℝ
  price : 0 < κ ∧ κ^2 = boseScale (1/2)/(3*Real.pi)
  volume : χ ∈ Set.Icc (1:ℝ) 2 ∧ χ = 2*dagger r.b

variable {radius : Radius} (p : Calibration radius)
def kappa (hard : Bool) := p.κ * if hard then p.χ^(3/8:ℝ) else 1
def charge (hard : Bool) (W : ℝ) := kappa p hard * W^(3/8:ℝ)
def exponent (m : ℝ) := 4*Real.pi*m^2
def occupation (b x : ℝ) := (Real.exp (boseScale b*x)-1)⁻¹
def current (θ n z : ℝ) := Real.sin θ ^ 2 * (n*(1+z)-(1+n)*z)
def gap (x : ℝ) (hard : Bool) := 3*kappa p hard ^ 2*x/8
def volumeChange (a e m : ℝ) := 2*dagger radius.b*(1-e*m/((m/p.κ)^(8/3:ℝ)/a))

def calibrationTest :=
  boseScale (dagger radius.b) = 3*Real.pi*(kappa p true)^2 ∧
    ∀ x > (0:ℝ), ∀ hard : Bool, ∀ θ, Real.sin θ ≠ 0 →
      let b := if hard then dagger radius.b else 1/2
      let n := occupation b x
      current θ n (thermal (gap p x hard)) = 0 ∧
        ∀ z, (0 < current θ n z ↔ z < n) ∧ (current θ n z < 0 ↔ n < z)

def low (a : ℝ) := Set.Ioc (0:ℝ) (a^(-3/4:ℝ))
def filling (a : ℝ) := Set.Icc (a^(-2/5:ℝ)) (a^(-1/4:ℝ))
def hardBand (a : ℝ) := Set.Ioo (a/25) (a/3)
def secondMarker (a h : ℝ) := |h-a^(-3/5:ℝ)| ≤ a^(-3/5:ℝ)/30

variable {n : ℕ}
def bandSum (c : Constants) (k : Shell n) (I : Set ℝ) :=
  ∑ i, if frequency c (k i) ∈ I then frequency c (k i) else 0
def num (c : Constants) (k : Shell n) (I : Set ℝ) :=
  (Finset.univ.filter fun i => frequency c (k i) ∈ I).card
def marker (a : ℝ) (copy : Bool) (h : ℝ) :=
  baseBump (20*a^(3/4:ℝ) * (h-a^(-1/2:ℝ) - if copy then a^(-3/4:ℝ)/2 else 0))

def price (c : Constants) (a : ℝ) (hard : Bool) (k : Shell n) :=
  let u := bandSum c k (low a)
  let v := bandSum c k (filling a)
  if hard then charge p true (a*v)+u else charge p false (a*(u+v))

def row (c : Constants) (a : ℝ) (copy hard : Bool) (q : Space3) (k : Shell n) (σ : Spins n) :=
  let l := bandSum c k (low a)
  let h := bandSum c k (hardBand a)
  let d := num c k (hardBand a)
  let e := num c k {v | secondMarker a v}
  let total := q + c.length • (∑ i, k i)
  let f := price p c a hard k - (if hard then l else 0)
  ‖q‖ ≤ a^(-7/8:ℝ) ∧ (n:ℝ)+3 ≤ a^5 ∧
    ‖total‖ ≤ (if copy then a/50 else a^(1/16:ℝ)) ∧ |f-a| ≤ 8*a^(3/4:ℝ) ∧
    (∀ i, let h := frequency c (k i)
          h ∈ low a ∨ h ∈ filling a ∨
            (σ i = sc ∧ (h ∈ hardBand a ∨ (copy ∧ secondMarker a h)))) ∧
    (e = 0 ∨ (copy ∧ e = 3)) ∧
    if hard then (d = 8 ∨ d = 9) ∧ l ≤ (if copy then 2*a else a/3) ∧ |h-f| ≤ a^(1/10:ℝ)
    else ¬copy ∧ d = 0 ∧ l ≤ a^(17/16:ℝ)

/-- Symmetrize the unnormalized marker on its total-momentum fibre.
The residual scalar coefficient absorbs the fibre normalization. -/
def sectionWave (_x : Realized c) (a : ℝ) (copy hard : Bool) (U : Set ℝ)
    (g : Space3 → Sector n) (k : Shell (n+3)) (σ : Spins (n+3)) :=
  ∑ τ : Equiv.Perm (Fin (n+3)),
    let y := fun i : Fin 3 => τ (Fin.natAdd n i)
    let z := fun i : Fin n => τ (Fin.castAdd 3 i)
    let q := c.length • ∑ i, k (y i)
    if (∀ i, σ (y i) = sc) ∧ row p c a copy hard q (k ∘ z) (σ ∘ z) ∧
        price p c a hard (k ∘ z) ∈ U then
      (∏ i, marker a copy (frequency c (k (y i)))) * g q (k ∘ z) (σ ∘ z)
    else 0

def spanAt (x : Realized c) (first : ℕ) (copy : Bool) (U : Set ℝ) : Set x.H.E :=
  closure (Submodule.span ℂ {v | ∃ m ≥ first, ∃ (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
    (∀ k, k ≠ n+3 → x.F.wave k v =ᵐ[volume] 0) ∧
    x.F.wave (n+3) v =ᵐ[volume] sectionWave p x ((m:ℝ)^4) copy hard U g} : Set x.H.E)

def project {H : Hilbert} (P : Op H) := IsSelfAdjoint P ∧ P*P = P

structure Assignment (f : Factors x) (p : Calibration radius) where
  first : ℕ
  large : 1 < first
  P : Bool → Op x.H
  rows : ∀ b, project (P b) ∧ Set.range (P b) = spanAt p x first b Set.univ
  distinct : P false*P true = 0
  table : Spectrum x.H
  spectral : ∀ U, MeasurableSet U → ∀ b, Commute (P b) (table.P U) ∧
    Set.range (table.P U * P b) = spanAt p x first b U
  moving : Op x.H
  reserved : project moving ∧ P true * moving = moving
  fixed : Op x.H
  pa : fixed = P false + (P true-moving)
  compressed : Spectrum x.H
  price : ∀ v, v ∈ table.operator.domain →
    ∃ y, Graph table.operator (fixed v) y ∧ Graph compressed.operator v (fixed y)
  I₁ : Iso x.H x.H
  I₂ : Iso x.H x.H
  completion : projector I₁ = 1-fixed ∧
    projector I₂ = 1-pullOp f.binding.symm fixed ∧
    ∀ v, f.binding v = f.binding (fixed v) + I₂ (I₁.toContinuousLinearMap.adjoint v)
  unmoved : ∀ v, f.occupied (fixed v) = fixed v ∧ f.finalMap (fixed v) = f.stopped (fixed v)
  narrow : ∀ q > (0:ℝ), ∀ᶠ m in atTop,
    ∀ s ∈ Set.Icc (m/2) (2*m), ∀ t ∈ Set.Icc (m/2) (2*m), s ≤ t → ∀ v,
      fixed v = v → compressed.P (Set.Icc s t) v = v →
      let u := x.J v
      let a := m^(-q)
      ‖u-x.D.energy.P (Set.Icc (c.mass*(s-a)) (c.mass*(t+a))) u‖ ≤ a*‖v‖

theorem rowFixed {p : Calibration radius} (D : Assignment f p) (v : x.H.E) (h : D.fixed v = v) :
    f.finalMap v = f.stopped v := by
  simpa only [h] using (D.unmoved v).2

end Body
end BH
end QG.ScalarModel
