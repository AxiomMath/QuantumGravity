import QG.ScalarModel.LabHistory

/-! Volume III · Confidence at each mesh cut. Physical coherent readout, occupation leakage
from the smooth finite plane, demodulation and low increments for the two-scale carrier
comparison. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
abbrev Readings (d : ℕ) := Fin d → ℂ

def radiusSq {d : ℕ} (z : Readings d) := ∑ i, ‖z i‖^2

def coefficient {d : ℕ} (a : Fin d → ℕ) (z : Readings d) :=
  Real.exp (-radiusSq z/2) * ∏ i, z i ^ a i / Real.sqrt (a i).factorial

/-- Matrix elements of the coherent POVM in the physical number columns.
The remaining factor is untouched by its effects. -/
def coherentMeter {d : ℕ} (A : OscFrame w (Fin d))
    (I : Instrument x.H x.H Unit (Readings d)) :=
  ∀ Z, MeasurableSet Z → ∀ a b u v,
    ⟪A.V a u,(I.event () Z).pull 1 (A.V b v)⟫_ℂ =
      ⟪u,v⟫_ℂ * (∫ z in Z, coefficient a z * conj (coefficient b z)) / (Real.pi:ℂ)^d

variable {d j r : ℕ}

def projectOn (f : Fin d → Amp) (g : Amp) := ∑ i, pairAmp (f i) g • f i

def partialFock (x : Realized c) (f : Fin d → Amp) (P : Op x.H) :=
  IsSelfAdjoint P ∧ P*P = P ∧
    ∀ g, Amplitude g → P (x.F.expVec g) = x.F.expVec (projectOn f g)

def tone : Option (Fin 40) → ℝ
  | none => 0
  | some i => side i * (100+(i.val:ℝ))

def resolvedSlot (c : Constants) (j : ℕ) (R : ℝ) (f : Amp) (l : Option (Fin 40)) :=
  Annular f ∧
  ∀ k ∈ Function.support f,
    let S := physicalS j
    let h := c.length*‖k‖
    ‖(S*c.length) • k - (tone l*S*carrier j) • axis 2‖ ≤ R ∧
      match l with
      | none => h < 1 ∧ 1 ≤ R*S*h
      | some i => |h-bandSlot j i| < (j:ℝ)^(-3:ℤ) ∧ ∀ a b, f k (tt a b) = 0

structure Aperture (w : Field x) (j d : ℕ) where
  f : Fin d → Amp
  tag : Fin d → Option (Fin 40)
  all : Function.Surjective tag
  R : ℝ
  finite : 1 ≤ R ∧ ∀ i, resolvedSlot c j R (f i) (tag i)
  basis : ∀ i k, pairAmp (f i) (f k) = if i = k then 1 else 0
  P : Op x.H
  finitePlane : partialFock x f P
  modes : OscFrame w (Fin d)
  axes : ∀ i, modes.q i = (Complex.I / Real.sqrt 2) • f i ∧
    modes.p i = (-(Real.sqrt 2)⁻¹) • f i
  POVM : Instrument x.H x.H Unit (Readings d)
  measured : coherentMeter modes POVM

variable (Z : Aperture w j d)

def highOrLow (low : Bool) (z : Readings d) (phase : ℝ) : Amp :=
  ∑ i, if low ∧ (Z.tag i).isSome then 0 else
    (z i * cis (tone (Z.tag i)*phase)) • Z.f i

/-- Restore the modulation only after lifting each of the measured modes.
The real inverse transform includes the reflected conjugate. -/
def liftScores (z : Readings d) (low : Bool) (u : CarrierData) :=
  let b := physicalS j*c.length
  ∀ a θ (p : Space3), let phase := θ - physicalS j*carrier j*p 2
           let y := toEnergy c (highOrLow Z low z phase)
           u.q a θ p = position y a (b • p) ∧
             u.p a θ p = b * velocity y a (b • p)

def readBounds (C : ℝ) :=
  let S := physicalS j
  ∀ z, radiusSq z ≤ Z.R^2 →
    (∃ u, liftScores Z z false u ∧ Oscillatory S (S*carrier j) C u) ∧
    ∀ y, radiusSq y ≤ Z.R^2 → ∃ v, liftScores Z (y-z) true v ∧
      LowRestart S ((j:ℝ)^(-1/2:ℝ)) v

def approximates (A : OscFrame w ι) (B : DialBank x r) (ε : ℝ) :=
  let close := fun f => normAmp (projectOn Z.f f - f) ≤ ε
  (∀ i, close (A.q i) ∧ close (A.p i)) ∧
    ∀ s k, close (B.f s k) ∧ close (realMate (B.f s k))

def confidence (ρ : State x.H) (ε : ℝ) :=
  let cover := unitaryOp x.J * Z.P * (unitaryOp x.J).adjoint
  ∃ μ, Prints Z.POVM () ρ μ ∧
    (1 - probability ρ cover) + μ.real {z | Z.R^2 < radiusSq z} ≤ ε^2

def checkedHistory (s : Program) (n : ℕ) (t ε : ℝ)
    (σ : State x.H) {A : OscFrame w ι} (o : Opening A) :=
  let S := physicalS j
  (∀ a ∈ Set.Icc (-S) t, ∃ ρ,
    Reduced (waitMap x ((a+S)*c.length)) σ ρ ∧ confidence Z ρ ε) ∧
  ∀ input ∈ allowed, ∀ a ∈ Set.Icc t (terminal s S n .second + window S n),
    ∃ ρ, Reduced (o.localOutput (a-t)) input ρ ∧ confidence Z ρ ε

/-- Both the scaled clock mesh and the envelope width are resolved.
The extra allowance covers all slot faces and a requested instant. -/
def pricedMesh (Z : Aperture w j d) (n q steps : ℕ) (ξ : ℝ) :=
  n^6 ≤ steps ∧ 1 ≤ steps*ξ ∧ (Z.R + d + steps)^q ≤ (j:ℝ)

def perCut (n steps : ℕ) (ε : ℝ) := ε / (5*steps + 8*n + 40)

theorem lowIndependent (z : Readings d) (θ : ℝ) :
    highOrLow Z true z θ = highOrLow Z true z 0 := by
  apply Finset.sum_congr rfl
  intro i _
  cases Z.tag i <;> simp [tone]

end Lab

end QG.ScalarModel
