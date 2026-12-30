import QG.ScalarModel.BlackHoles.Combine

/-! Volume V · Fixed choice on the full continuum of radii, two signed images and the
square-root defect on the whole late space. -/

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
namespace IdleLaw

abbrev Live (B : BH.System w f J F) := {s : Setting // activeKey B s}
structure Table (B : BH.System w f J F) where
  atKey : ∀ s : Live B, Opening B s.val
  dense : ∀ i, ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
    let d := (atKey s).d
    i ∈ d.list ∧ d.low ≤ ε ∧ 1/ε ≤ d.high ∧ 0 < d.x₀ ∧ d.x₀ ≤ ε ∧
      d.ε ≤ ε ∧ 4*Real.pi-d.rate ≤ ε
  bounds : ∀ n, ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
    let v := atKey s
    v.noSlots ≤ r j^(2+ε) ∧ v.orient ≤ dimension v.d v.initial ∧
      (∀ k, |iteratedDeriv n v.join.χ k| ≤ r j^((n:ℝ)+ε)) ∧
      tsupport v.join.χ ⊆ Set.Icc (r j^(-1-ε)) (r j^(-1+ε)) ∧
      ∀ i ∈ v.d.list, i.degree ≤ r j^ε

def activated (B : BH.System w f J F) (v : Table B) (s : Setting) (u : ℝ) :=
  if h : activeKey B s then gamma (v.atKey ⟨s,h⟩) u else 0

def lateInput (f : Factors x) (v : x.H.E) :=
  f.binding.symm (f.placement.symm ((f.regular.trans f.particle).symm v))

def copyRange (x : Realized c) (a : ℝ) (v : x.H.E) :=
  ∀ n, ∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 →
    (n = 5 ∨ n = 6) ∧ Body.energy c k ∈ Set.Icc a (a+1) ∧ ∀ i, j i = sc

def roundedSum {n : ℕ} (c : Constants) (k : Shell n) :=
  sumEnergy c k (fun q => rounded q ^ 2/(1+rounded q))

def clockGroup (R : ℝ) (j : Component) (h : ℝ) :=
  (j ≠ sc ∧ R^(4/5:ℝ) < h) ∨ (j = sc ∧ h ∈ Set.Icc (R^(54/100:ℝ)) (R^(56/100:ℝ)))

def clockParticles {n : ℕ} (c : Constants) (R : ℝ) (k : Shell n) (j : Spins n) :=
  Finset.univ.filter fun i => clockGroup R (j i) (frequency c (k i))
def goodClock {n : ℕ} (c : Constants) (R : ℝ) (k : Shell n) (j : Spins n) :=
  let I := clockParticles c R k j
  (I.filter fun i => j i ≠ sc).card = 16 ∧ (I.filter fun i => j i = sc).card ≤ 1

def allowed (x : Realized c) (R : ℝ) (v : x.H.E) :=
  ∀ n, ∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 →
    goodClock c R k j ∧ ‖Body.momentum c k‖ ≤ 0.02*R ∧
    let I := (clockParticles c R k j)ᶜ
    let h := frequency c ∘ k
    let D := ∑ i ∈ I, h i
    let T := ∑ i ∈ I, rounded (h i)^2/(1+rounded (h i))
    (D ∈ Set.Icc (0.1*R) (6*R) ∧ T ≤ R^(7/10:ℝ) ∧
      (∀ i ∈ I, h i ≤ R^(9/20:ℝ)) ∧ I.card ≤ R^4) ∨
    ∃ m > R^(9/10:ℝ), (I.filter fun i => j i = sc ∧ h i ∈ Body.hardBand m).card = 8

variable {b : Radius} {p : Body.Calibration b}
structure Placement (M : Body.Assignment f p) (T : Table B) where
  Q : ℕ → Op x.H
  late : ∀ j, Body.project (Q j)
  apart : Pairwise (fun i j => Q i*Q j = 0)
  original : ∀ v, HasSum (fun j => Q j v) (f.occupied (M.moving (f.occupied.symm v)))
  sigma : ℕ → Spectral x.H (Setting × ℝ)
  signs : ∀ j, ∀ v, Q j v = v → ∀ᵐ y ∂(sigma j).law v, y.1.1 = j
  A : ℕ → Op x.H
  root : ℕ → Op x.H
  D₀ : ℕ → Op x.H
  place : ∀ j, A j * Q j = A j ∧ ‖A j‖ ≤ 1 ∧ 0 ≤ root j ∧
    root j*root j = Q j-(A j).adjoint*A j ∧ (D₀ j).adjoint*D₀ j = Q j ∧
    (A j).adjoint*D₀ j = 0 ∧ ∀ v,
      allowed x (r j) (A j v) ∧ copyRange x (8*r j) (D₀ j v)
  second : ℕ → Op x.H
  complete : ∀ j v, second j v = A j v+D₀ j (root j v) ∧
    copyRange x (16*r j) (f.emission (second j v))
  I : ℕ → Op x.H
  image : ∀ j v, I j v = f.occupied (f.emission (second j v))
  cosine : ℕ → Op x.H
  sine : ℕ → Op x.H
  angle : ∀ j, cosine j = (sigma j).bounded (fun y => ↑(Real.cos (activated B T y.1 y.2))) * Q j ∧
    sine j = (sigma j).bounded (fun y => ↑(Real.sin (activated B T y.1 y.2))) * Q j
  turn : ∀ j v w, f.clockRotation (Q j v + I j w) =
    cosine j v - sine j w + I j (sine j v + cosine j w)
  rest : ∀ v, (∀ j, Q j v = 0 ∧ (I j).adjoint v = 0) → f.clockRotation v = v
  originalImage : ∀ j v, f.emission (f.occupied.symm (Q j v)) = f.occupied.symm (Q j v)
  assigned : ∀ j v, x.J.symm (f.stopped (f.occupied.symm (Q j v))) =
    f.occupied.symm (cosine j v) + second j (sine j v)
end IdleLaw

end BH
end QG.ScalarModel
