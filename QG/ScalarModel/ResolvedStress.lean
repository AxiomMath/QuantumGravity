import QG.ScalarModel.LabProgram

/-! Volume III · Fixed vacuum-subtracted split products on the smooth joint graphs,
one-sided proper averages and proper balls. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c}

def properBall (g : Metric3) (a : Space3) (d : ℝ) : Set Space3 :=
  {r | ∃ u : ℝ → Space3, ContDiff ℝ 1 u ∧ u 0 = a ∧ u 1 = r ∧
    (∫ t in (0 : ℝ)..1, Real.sqrt (∑ i, ∑ j, g (u t) i j * deriv u t i * deriv u t j)) < d}

def weakCost (g : Metric3) (G d L C : ℝ) (T : Function3) : Prop :=
  ∀ r ∈ Set.Icc (d/4) L, ∀ a, let B := properBall g a r
    let f := fun y => T y * Real.sqrt (g y).det
    IntegrableOn f B ∧ 2*G/r * (∫ y in B, f y) ≤ C ∧
      2*G/r * (∫ y in B, f y) < 1/10

namespace Lab

def unitBump (u : Test) (δ : ℝ) (x : Space3) : Prop :=
  0 < δ ∧ HasCompactSupport u ∧ tsupport u ⊆ Metric.ball x δ ∧ (∀ y, 0 ≤ u y) ∧
    (∫ y, u y) = 1

def bump1 (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n f) ∧ tsupport f ⊆ Set.Ioo (-δ) δ ∧
  (∀ s, 0 ≤ f s) ∧ (∫ s, f s) = 1

/-- Fix the averaging shapes before any measured history or mesh. -/
structure Smoothing where
  u : Test
  f : ℝ → ℝ
  χ : ℝ → ℝ
  space : unitBump u 1 0
  time : bump1 f 1
  proper : bump1 χ 1 ∧ tsupport χ ⊆ Set.Ioo 0 1

def priceBound (x : Realized c) (C ρ : ℝ) (A : PartialOp x.H) :=
  2 ≤ ρ → ∀ v, let u := x.J.symm v
    (∀ m : ℕ, u ∈ (x.F.number.power m).domain ∧ u ∈ (x.F.energy.power m).domain) →
    ∃ y p q, Graph A v y ∧ Graph (x.F.number.power 5) u p ∧ Graph (x.F.energy.power 5) u q ∧
      ‖y‖ ≤ C*ρ^(-3:ℤ)*(1+Real.log ρ)^C*(‖p‖+‖q‖)

def localY (c : Constants) (h : Mat3) (E : Mat3) (u : Test) (j : Index) (z : Label) : Prop :=
  E.PosDef ∧ E * h * E.transpose = 1 ∧
  Fin.cases (z = ((0, (-c.hbar / Real.sqrt h.det) • u), 0))
    (fun k => z.1 = 0 ∧ z.2.1 = 0 ∧ ∀ r, z.2.2 r =
      -c.hbar * ∑ i, E k i * partialD u i r) j

def bilinear (x : Realized c) (z : Index → Label) (v : x.H.E) (B : Tensor) : Prop :=
  ∃ y : Index → x.H.E, (∀ i, Graph (x.D.field (z i)).operator v (y i)) ∧
    ∀ i j, B i j = (⟪y i, y j⟫_ℂ).re

def frameRow (B : Tensor) : Tensor :=
  let t := ∑ i : Axis, B i.succ i.succ
  Matrix.of <| Fin.cases (Fin.cases ((B 0 0+t)/2) (fun i => B 0 i.succ))
    (fun i => Fin.cases (B 0 i.succ) (fun j => B i.succ j.succ + kr i j * (B 0 0-t)/2))

def offset (x : Realized c) (s : ℝ) (v : x.H.E) :=
  x.J (x.F.free s (x.J.symm v))

/-- Operator-valued distributions are tested on all columns by polarization.
The unsplit products are formed before the ordinary comparison rotation. -/
def splitRow (x : Realized c) (R : Smoothing) (C ρ : ℝ) (h : Mat3) (r : Space3) (i j : Index)
    (A : PartialOp x.H) : Prop :=
  ∃ (E : Mat3) (f : ℝ → ℝ) (u : Test) (b : ℕ → Space3 → Test)
    (z : ℕ → Space3 → Index → Label),
    priceBound x C ρ A ∧
    (∀ v w u z, Graph A v w → Graph A u z → ⟪v,z⟫_ℂ = ⟪w,u⟫_ℂ) ∧ bump1 f ρ ∧ unitBump u ρ r ∧
    (∀ s, f s = R.f (s/ρ)/ρ) ∧ (∀ y, u y = R.u (ρ⁻¹ • (y-r))/ρ^3) ∧
    (∀ n a, unitBump (b n a) ((n+1 : ℝ)⁻¹) a ∧
      (∀ y, b n a y = (n+1:ℝ)^3 * R.u ((n+1:ℝ) • (y-a))) ∧
      ∀ k, localY c h E (b n a) k (z n a k)) ∧
    ∀ v y, Graph A v y → ∃ F : ℕ → ℝ → Space3 → ℝ,
      (∀ n s a, ∃ B D, bilinear x (z n a) (offset x s v) B ∧ bilinear x (z n a) x.o D ∧
        F n s a = frameRow (B - (‖v‖^2) • D) i j) ∧
      (∀ n, Integrable (fun p : ℝ × Space3 => f p.1 * u p.2 * F n p.1 p.2)) ∧
      Tendsto (fun n => ∫ s, f s * ∫ a, u a * F n s a) atTop (𝓝 (⟪v,y⟫_ℂ).re)

def properAverage (x : Realized c) (R : Smoothing) (C : ℝ) (I : Set ℝ) (d : ℝ) (g : Metric4) (p : Four) (i j : Index)
    (A : PartialOp x.H) : Prop :=
  ∃ (χ : ℝ → ℝ) (t : ℝ → ℝ) (B : ℝ → PartialOp x.H),
    let dir : ℝ := if p.1 + d/2 ∈ I then 1 else -1
    bump1 χ (d/4) ∧ t 0 = p.1 ∧
    (∀ s, χ s = R.χ (dir*4*s/d)*4/d) ∧
    (∀ s, dir*s ∈ Set.Icc 0 (d/4) → t s ∈ I ∧
      HasDerivAt t (Real.sqrt (-g (t s,p.2) 0 0))⁻¹ s) ∧
    (∀ s ∈ tsupport χ,
      splitRow x R C (d/1000) (spatialBlock (g (t s,p.2))) p.2 i j (B s)) ∧
    ∀ v y, Graph A v y → ∃ b : ℝ → x.H.E,
      (∀ s ∈ tsupport χ, Graph (B s) (x.wait (t s - p.1) v) (b s)) ∧
      let F := fun s => χ s • x.wait (p.1 - t s) (b s)
      Integrable F ∧ y = ∫ s, F s

def Resolved (x : Realized c) (R : Smoothing) (I : Set ℝ) (S d C ε : ℝ) (g : Metric4) (t : ℝ) (σ : State x.H) :=
  ∃ T : Function3, (∀ r, 0 ≤ T r ∧ d^2*T r ≤ S ^ (-1+ε) ∧ ∀ i j,
    ∃ A, properAverage x R C I (d*c.length) g (t*c.length,r) i j A ∧
      appliesRms σ A 0 (T r / c.length^2)) ∧
    weakCost (fun r => spatialBlock (g (t*c.length,r))) c.G (d*c.length)
      (C*S*c.length) (C*c.G*S^(-0.4 : ℝ)*(S/d)^2)
      (fun r => T r / c.length^2 + S^(-0.4 : ℝ)/(d*c.length)^2)

end Lab
end QG.ScalarModel
