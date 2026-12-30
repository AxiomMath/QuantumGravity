import QG.ScalarModel.BlackHoles.SharpGuard

/-! Two-sided spatial localization with both TT components in their Cartesian inclusion.
See Volume I §9.4.2, `sp:I:sec:spatial-test`. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

namespace Guard
variable {n : ℕ}

def spatialBand (j : ℕ) : Set ℝ :=
  Set.Icc ((r j)^(-1-1/100:ℝ)) ((r j)^(-1+1/100:ℝ))

def cellEnergy (b : ℕ) := (64/(1+(b:ℝ)))^16
def outside (c : Constants) (j : ℕ) (k : Shell n) :=
  (∑ i, if leg c (k i) ∈ spatialBand j then 0 else leg c (k i))/r j

/-- k at the two tagged indices now holds the two positions in physical
units. All other indices still carry the spectator momenta. -/
def twoLegs (c : Constants) (i t : Fin n) (a b : ℕ) (v : Sector n)
    (k : Shell n) (l : Spins n) : ℂ :=
  (∫ p : Space3 × Space3,
    if leg c p.1 = cellEnergy a ∧ leg c p.2 = cellEnergy b then
      cis (⟪p.1,k i⟫_ℝ+⟪p.2,k t⟫_ℝ) * v (Function.update (Function.update k i p.1) t p.2) l
    else 0) / (2*Real.pi)^3

def cellPair (c : Constants) (j : ℕ) (i t : Fin n) (v : Sector n) (p : ℕ × ℕ) : ℝ :=
  let a := cellEnergy p.1
  let b := cellEnergy p.2
  if a ∈ spatialBand j ∧ b ∈ spatialBand j then
    a*b/(r j)^2 * ∫ k : Shell n in {k | c.length * (r j)^(5/4:ℝ) < ‖k i-k t‖},
      ∑ l, ‖twoLegs c i t p.1 p.2 v k l‖^2
  else 0

def distanceForm (c : Constants) (j : ℕ) (v : Sector n) :=
  (∫ k, outside c j k * ∑ l, ‖v k l‖^2) +
    ∑ i, ∑ t, if i ≠ t then ∑' p, cellPair c j i t v p else 0

/-- The diagonal form determines the operator on every bounded number
and rounded-energy sector, including all off-diagonal matrix elements. -/
def distance (b : Cut x s J) (j : ℕ) (L : Spectrum x.H) :=
  L.nonnegative ∧ (∀ B, MeasurableSet B → ∀ D, MeasurableSet D → Commute (b.a.P B) (L.P D)) ∧
    ∀ (N : ℕ) v, x.F.number.P (Set.Iic N) v = v → b.a.P (Set.Iic N) v = v →
      ∃ y, Graph L.operator v y ∧
        HasSum (fun n => distanceForm c j (x.F.wave n v)) (⟪v,y⟫_ℂ).re

def localizer (b : Cut x s J) (G : Op x.H) :=
  IsSelfAdjoint G ∧ 0 ≤ G ∧ G ≤ 1 ∧
    ∃ q, step q (1/2) 1 ∧ ∃ L : ℕ → Spectrum x.H,
      (∀ j ≥ s.floor, distance b j (L j)) ∧
      ∀ v, HasSum (fun j =>
        let w := b.a.bounded fun e => ↑(s.χ j e ^ 2)
        w ((L j).bounded (fun t => ↑(1-q ((r j)^(1/256:ℝ)*t))) v))
        (G v - b.a.bounded (fun e => ↑(s.lowχ e ^ 2)) v)

end Guard

end BH

end QG.ScalarModel
