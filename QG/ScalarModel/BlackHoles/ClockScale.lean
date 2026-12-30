import QG.ScalarModel.BlackHoles.LaunchPair

/-! Volumes IV and V · Common rounded energies, clock schedule and the low row of the
square partition. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

def step (q : ℝ → ℝ) (a b : ℝ) :=
  a < b ∧ (∀ n : ℕ, ContDiff ℝ n q) ∧ Monotone q ∧
    (∀ t ≤ a, q t = 0) ∧ ∀ t ≥ b, q t = 1

def r (j : ℕ) := (2:ℝ)^j
def rounded (h : ℝ) :=
  if 0 < h ∧ h < 1 then (64/(1+⌊64*h^(-1/16:ℝ)⌋₊ : ℝ))^16 else h
def sumEnergy {n : ℕ} (c : Constants) (k : Shell n) (b : ℝ → ℝ) :=
  ∑ i, b (frequency c (k i))

def scaledEdge (b R h : ℝ) := if R*h ≤ b^2 then h/R else 0

structure Schedule where
  floor : ℕ
  h : ℕ → ℝ
  Λ : ℕ → ℝ
  band : ℕ → ℝ
  m : ℕ → ℕ
  ζ : ℕ → ℝ
  slow : ∀ u ∈ [h,Λ,band,fun j => (m j:ℝ)], Tendsto u atTop atTop ∧
    subpower atTop r u 0 ∧ ∀ j, 0 < u j
  adjacent : ∀ j, h (j+1)/h j ∈ Set.Icc (1:ℝ) 1.02
  aperture : ∀ j, 1+Real.log (r j) ≤ band j
  χ : ℕ → ℝ → ℝ
  support : ∀ j, (∀ n : ℕ, ContDiff ℝ n (χ j)) ∧
    tsupport (χ j) ⊆ Set.Icc (r j/2) (2*r j) ∧ ∀ t, 0 ≤ χ j t
  unit : ∀ t ≥ 2*r floor, HasSum (fun j => (χ (j+floor) t)^2) 1
  lowχ : ℝ → ℝ
  inactive : (∀ j < floor, χ j = 0) ∧ (∀ n : ℕ, ContDiff ℝ n lowχ) ∧
    (∀ t ≤ r floor/2, lowχ t = 1) ∧ (∀ t ≥ 2*r floor, lowχ t = 0) ∧
    ∀ t ≥ 0, HasSum (fun j => (χ j t)^2) (1-lowχ t^2)
  q : ℝ → ℝ
  b : ℝ → ℝ
  trigger : step q 1 2 ∧ step b (5/2) 3
  B : ℝ → ℝ
  speed : HasCompactSupport B ∧ (∀ m : ℕ, ContDiff ℝ m B) ∧ ∀ t, |t| ≤ 1 → B t = t
  clip : ℝ → ℝ
  security : (∀ m : ℕ, ContDiff ℝ m clip) ∧ (∀ t, clip t ∈ Set.Icc (1/3:ℝ) 3) ∧
    ∀ t ∈ Set.Icc (5/12:ℝ) (9/4), clip t = t

variable (s : Schedule)
def gain (j : ℕ) := r j ^ (1/((s.m j:ℝ)+16))
def clockSpeed (j : ℕ) := (gain s j)⁻¹
def Δ (j : ℕ) := clockSpeed s j*r j*s.h j
def weight (j : ℕ) := (gain s j)^2

def mesh :=
  Tendsto (fun j => s.ζ j*r j/(gain s j)^4) atTop (𝓝 1) ∧
    Tendsto (gain s) atTop atTop ∧
    ∀ j, 0 < s.ζ j ∧ ∃ n : ℕ, (n:ℝ)*s.ζ j = 1/8
def active (R : ℝ) (j : ℕ) := r j ∈ Set.Icc (R/4) (4*R)
def activation (R : ℝ) := 100*R*sSup (s.h '' {j | active R j})
def uStar (u : ℝ) := 120*u*∑' j, s.χ j u ^ 2 * s.h j

end BH
end QG.ScalarModel
