import QG.ScalarModel.BlackHoles.BandTriples

/-! Volume V · Commuting high-energy tests, number support and independent smooth input
column. -/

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

def sharp (c : Constants) (s : Schedule) (base J : ℝ) (k : Shell n) :=
  let a := A c k
  base ≤ a ∧ 1+B c k ≤ a^(3/4:ℝ) ∧
    ‖c.length • (∑ i, k i)‖ ≤ a/(1000*Real.log a) ∧ J ≤ square c s k

structure Steps where
  floor : ℝ → ℝ
  ratio : ℝ → ℝ
  momentum : ℝ → ℝ
  square : ℝ → ℝ
  triple : ℝ → ℝ
  number : ℝ → ℝ
  support : step floor 1 2 ∧ step ratio (1/2) (3/4) ∧ step momentum (1/2) 1 ∧
    step square 1 2 ∧ step triple 1 2 ∧ step number 1 2
  counts : ℕ → ℝ → ℝ
  dyadic : (∀ i, (∀ m : ℕ, ContDiff ℝ m (counts i)) ∧
    tsupport (counts i) ⊆ Set.Icc (r (i+1)/2) (2*r (i+1))) ∧
      ∀ t ≥ 2, HasSum (fun i => (counts i t)^2) 1

def smooth (c : Constants) (s : Schedule) (base J : ℝ) (b : Steps) (k : Shell n) :=
  let a := A c k
  b.floor (a/base) * (1-b.ratio (Real.log (1+B c k)/Real.log a)) *
    (1-b.momentum (1000*‖c.length • (∑ i, k i)‖*Real.log a/a)) * b.square (square c s k/J)

def inCount (c : Constants) (k : Shell n) : Prop := n ≤ 2*(1+A c k)^6
def angle (c : Constants) (b : Steps) (k : Shell n) :=
  Real.pi*b.number (n/(1+A c k)^6)/2

def numberRow (c : Constants) (b : Steps) (k : Shell n) : ℕ → ℝ
  | 0 => Real.cos (angle c b k)
  | i+1 => Real.sin (angle c b k) * b.counts i n

structure Cut (x : Realized c) (s : Schedule) (J : ℝ) where
  base : ℝ
  high : 0 < s.floor ∧ 2*r s.floor ≤ base ∧ 0 < J
  steps : Steps
  w : ℝ → ℝ
  slow : Monotone w ∧ (∀ t, 1 ≤ w t) ∧ Tendsto w atTop atTop ∧ subpower atTop id w 0
  a : Spectrum x.H
  roundedSum : diagonal x a (fun _ k _ => A c k)
  M : Spectrum x.H
  separated : selector x s w M
  Pg : Op x.H
  region : IsSelfAdjoint Pg ∧ Pg*Pg = Pg ∧ ∀ v n, ∀ᵐ k ∂volume,
    x.F.wave n (Pg v) k =
      if sharp c s base J k then x.F.wave n (M.P (Set.Ici 1) v) k else 0
  guardOp : Op x.H
  switches : IsSelfAdjoint guardOp ∧ Pg*guardOp = guardOp ∧ ∀ v n, ∀ᵐ k ∂volume,
    x.F.wave n (guardOp v) k =
      smooth c s base J steps k • x.F.wave n (M.bounded (fun t => ↑(steps.triple t)) v) k
  rows : ℕ → Op x.H
  split : (∀ i v n, ∀ᵐ k ∂volume, x.F.wave n (rows i v) k =
    numberRow c steps k i • x.F.wave n v k) ∧
    ∀ v, Pg v = v → HasSum (fun i => ‖rows i v‖^2) (‖v‖^2)

def first (b : Cut x s J) (P : Op x.H) :=
  IsSelfAdjoint P ∧ P*P = P ∧ P*b.Pg = P ∧ P*b.rows 0*b.Pg = b.rows 0*b.Pg ∧
    ∀ v n, ∀ᵐ k ∂volume, x.F.wave n (P v) k =
      if inCount c k then x.F.wave n (b.Pg v) k else 0

theorem firstRow (b : Cut x s J) (P : Op x.H) (h : first b P) (v : x.H.E)
    (hv : b.Pg v = v) : P (b.rows 0 v) = b.rows 0 v := by
  have e := DFunLike.congr_fun h.2.2.2.1 v
  change P (b.rows 0 (b.Pg v)) = b.rows 0 (b.Pg v) at e
  rwa [hv] at e

end Guard

end BH

end QG.ScalarModel
