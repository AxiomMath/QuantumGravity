import QG.ScalarModel.BlackHoles.Material

/-! Volume V · Trapped neighbours, timelike tube, merger, area and rate on the prescribed
interiors. -/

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

open RecordTape Page
namespace Late

variable {b : Radius} {j : Shell b} {D : Data F} {U : GeometryRead B i R}

def horizon (H : Mean j D U) (r : ℝ → ℝ) (t : ℝ) :=
  let p := (t,r t)
  0 < r t ∧ sign j D U p = 0 ∧ 0 < dr (sign j D U) p ∧
    (∀ a > r t, 0 < sign j D U (t,a)) ∧
    (∀ᶠ a in 𝓝[<] (r t), sign j D U (t,a) < 0) ∧
    (complete j D U H.N p).1 0 0 < 0 ∧ DifferentiableAt ℝ r t ∧ deriv r t < 0 ∧
    sqLength (baseMetric H.N (sign j D U) (tilt j D) p) (1,deriv r t) < 0

def area (r : ℝ → ℝ) (t : ℝ) := 4*Real.pi*(r t)^2
def rate (H : Mean j D U) (r : ℝ → ℝ) (y ε : ℝ) :=
  let t := R^3*y
  horizon H r t ∧ |area r t/(4*R^2)-capacity B.pair F i y| ≤ ε ∧
    |R*deriv (area r) t/4+8*Real.pi*alpha F/z B.pair F i y| ≤ ε

def correctionRate (j : Shell b) (D : Data F) (U : GeometryRead B i R)
    (r : ℝ → ℝ) (t c₀ ε : ℝ) :=
  let p := (t,r t)
  deriv r t/2 = (-D.power t+dv (Hpol j D U) p)/(1-2*dr (Msharp j D U) p) ∧
    |D.M t*(r t/2-D.M t)-c₀| ≤ ε

def errors (H : Mean j D U) (t current δ : ℝ) :=
  ∀ a > (0:ℝ), D.M t*j.x₁ ≤ a →
    4*Real.pi*a^2*‖complete j D U H.N (t,a)-frozen j D U t current a‖ ≤ δ

def merger (j : Shell b) (D : Data F) (U : GeometryRead B i R)
    (r : ℝ → ℝ) (ε : ℝ) :=
  ∃ m > t₀ R, D.M m = threshold j ∧ |m/R^3-extinction B.pair F i| ≤ ε ∧
    ∃ k : ℝ → ℝ,
      (∀ t ∈ Set.Ico (t₀ R) m,
        let F := fun a => sign j D U (t,a)
        0 < k t ∧ k t < r t ∧ deriv F (k t) < 0 ∧ 0 < deriv F (r t) ∧
          ∀ a > (0:ℝ), F a = 0 ↔ a = k t ∨ a = r t) ∧
      ContinuousWithinAt k (Set.Iic m) m ∧ ContinuousWithinAt r (Set.Iic m) m ∧
      k m = r m ∧ 0 < r m ∧ sign j D U (m,r m) = 0 ∧ dr (sign j D U) (m,r m) = 0 ∧
      (∀ t > m, r t = 0 ∧ ∀ a > (0:ℝ), 0 < sign j D U (t,a))

def interior (a : Pair J) (F : Barrier) (i : Bool) (idle : Bool) (γ y : ℝ) :=
  y ∈ Set.Icc (120+γ) (extinction a F i-γ) ∧ (idle → γ ≤ |y-sourceEnd a i|)

def shrink (H : Mean j D U) (r : ℝ → ℝ) (idle : Bool) (early : ℝ → ℝ) (ε γ : ℝ) :=
  merger j D U r ε ∧
    (∀ t ∈ Set.Icc (t₀ R) (t₀ R+R^2), errors H t (D.power t) (ε*R^(-2:ℤ))) ∧
    ∀ y, interior B.pair F i idle γ y →
      rate H r y ε ∧
      errors H (R^3*y) (early (R^3*y)) (R^((if idle then -4 else -13/4 : ℝ)+ε))

def innerCalibration (j : Shell b) (D : Data F) (U : GeometryRead B i R) (ε : ℝ) :=
  D.S.b = U.β ∧ j.η ≤ ε ∧ ∃ k, D.design = B.designs.design k ∧ 1/ε ≤ (k:ℝ)
end Late

end BH
end QG.ScalarModel
