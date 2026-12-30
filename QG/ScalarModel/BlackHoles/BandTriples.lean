import QG.ScalarModel.BlackHoles.ClockScale

/-! Rounded square and ordered three-leg selector. See `sp:I:eq:newguard`
and Volume I (9.24), `sp:I:eq:rounding-error`. -/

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

def A (c : Constants) (k : Shell n) := sumEnergy c k rounded
def B (c : Constants) (k : Shell n) := sumEnergy c k fun h => rounded h ^ 2/(1+rounded h)
def leg (c : Constants) (k : Space3) := rounded (frequency c k)
def band (c : Constants) (j : ℕ) (k : Space3) :=
  r j*leg c k ∈ Set.Ioo ((Real.log (r j))⁻¹) (Real.log (r j))

def square (c : Constants) (s : Schedule) (k : Shell n) :=
  ∑' j, (s.χ j (A c k))^2 * ∑ i, if band c j (k i) then (leg c (k i))^2 else 0

def retained (c : Constants) (j : ℕ) (k : Shell 3) :=
  (∀ a, band c j (k a)) ∧ ∀ a b, a ≠ b →
    1/2 < ‖‖k a‖⁻¹ • k a - ‖k b‖⁻¹ • k b‖

def frame (Q : Mat3) := Q.transpose*Q = 1 ∧ Q.det = 1
def frames (μ : Measure Mat3) :=
  IsProbabilityMeasure μ ∧ (∀ᵐ Q ∂μ, frame Q) ∧ ∀ Q, frame Q → μ.map (fun A => Q*A) = μ

def cell (c : Constants) (j : ℕ) (Q : Mat3) (v : Space3) :=
  (leg c v, fun i => ⌊(r j)^(1/4:ℝ)*r j*c.length*Q.mulVec v i⌋)

def third (k : Shell 3) (p : Space3 × Space3) : Shell 3 :=
  ![p.1,p.2, (∑ i, k i) - p.1 - p.2]

def fibre (c : Constants) (j : ℕ) (Q : Mat3) (k : Shell 3) :=
  {p | retained c j (third k p) ∧ ∀ i, cell c j Q (third k p i) = cell c j Q (k i)}

def insertThree (k : Shell n) (a : Fin 3 ↪ Fin n) (u : Shell 3) : Shell n :=
  Function.update (Function.update (Function.update k (a 0) (u 0)) (a 1) (u 1)) (a 2) (u 2)

/-- The two free momenta carry conditional Lebesgue measure. Division
by a zero cell volume gives the zero operator on that cell. -/
def average (c : Constants) (j : ℕ) (Q : Mat3) (v : Sector n) (a : Fin 3 ↪ Fin n)
    (k : Shell n) (l : Spins n) :=
  let t := k ∘ a
  let D := fibre c j Q t
  if (∀ i, l (a i) = sc) ∧ retained c j t then
    (∫ p in D, v (insertThree k a (third t p)) l) / volume.real D
  else 0

/-- All injections occur with the same weight. The three slots of each
cell use the same partition, so permutations are averaged in this sum. -/
def triples (c : Constants) (μ : Measure Mat3) (j : ℕ) (v : Sector n) (k : Shell n)
    (l : Spins n) : ℂ :=
  (∑ a : Fin 3 ↪ Fin n, ∫ Q, (average c j Q v a k l + average c j (-Q) v a k l)/2 ∂μ) /
    (r j)^6

def selector (x : Realized c) (s : Schedule) (w : ℝ → ℝ) (M : Spectrum x.H) :=
  M.nonnegative ∧ ∃ μ, frames μ ∧ ∀ (N : ℕ) v, x.F.number.P (Set.Iic N) v = v →
    ∃ y, Graph M.operator v y ∧ ∀ n, ∀ᵐ k ∂volume, ∀ l,
      HasSum (fun j => ((w (A c k)*s.χ j (A c k)^2 : ℝ) : ℂ) *
        triples c μ j (x.F.wave n v) k l) (x.F.wave n y k l)

theorem separated (c : Constants) (j : ℕ) (k : Shell 3) (h : retained c j k) :
    1/2 < ‖‖k 0‖⁻¹ • k 0 - ‖k 1‖⁻¹ • k 1‖ := h.2 0 1 (by decide)

end Guard

end BH

end QG.ScalarModel
