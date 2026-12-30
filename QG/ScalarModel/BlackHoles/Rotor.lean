import QG.ScalarModel.BlackHoles.Flight

/-! Volume V · Relative position and rotor, flattened plateau and free base price including
idle equipment. -/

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
namespace Driven

abbrev Pose := Space3 × Mat3
def degree (n : ℕ) : Submodule ℂ (Mat3 → ℂ) :=
  Submodule.span ℂ {f | ∃ k ≤ n, ∃ i j : Fin k → Axis, f = fun Q => ∏ r, (Q (i r) (j r) : ℂ)}

/-- The new matrix coefficients at polynomial degree j carry spin j. -/
def angular (μ : Measure Mat3) (n : ℕ) (Y : Mat3 → ℂ) :=
  Y ∈ degree n ∧ ∀ j < n, ∀ g ∈ degree j, (∫ A, conj (g A)*Y A ∂μ) = 0

structure Rotor (d : Mesh) (R : ℝ) where
  p : ℝ
  D : ℝ
  support : 1 ≤ p ∧ 10*Lw d R ≤ D
  μ : Measure Mat3
  uniform : uniformFrames μ
  body : Hilbert
  wave : body.E → Pose → ℂ
  coordinates : ∀ v w, MemLp (wave v) 2 (volume.prod μ) ∧
    ⟪v,w⟫_ℂ = ∫ a, conj (wave v a)*wave w a ∂volume.prod μ
  total : ∀ f : Pose → ℂ, MemLp f 2 (volume.prod μ) → ∃ v, wave v =ᵐ[volume.prod μ] f
  price : Spectrum body
  energy : ∀ j Y, angular μ j Y → ∀ (f : Space3 → ℂ) v,
    wave v =ᵐ[volume.prod μ] (fun a => f a.1*Y a.2) → ∀ t,
      let s := ⌈R*p⌉₊
      let e := fun k : Space3 =>
        Real.sqrt (p^6+max (‖k‖^2) (p^2)) +
          max ((j:ℝ)*(j+1)) ((s:ℝ)*(s+1))/(2*p^3*D^2)
      wave (price.bounded (forward 1 t) v) =ᵐ[volume.prod μ]
        (fun a => forward 1 t (e a.1)*f a.1*Y a.2)
  initial : body.E
  prepared : ‖initial‖ = 1 ∧ ∃ f : Function3, (∀ k : ℕ, ContDiff ℝ k f) ∧
    (∀ u v, ‖u‖ = ‖v‖ → f u = f v) ∧ tsupport f ⊆ Metric.ball 0 (p/8) ∧
      wave initial =ᵐ[volume.prod μ] fun a =>
        ↑(f a.1*((1+a.2.trace)/4)^(⌈R*p⌉₊/8))

def pose (x : Realized c) (y : Pose) (Q : Lorentz) (v : x.H.E) :=
  let p := x.C.charge.bounded (character c.hbar (0,c.length • y.1))
  p (x.Q.boosts Q v)

def isRotation (Q : Lorentz) (A : Mat3) :=
  ∀ p : Four, (Q.L p).1 = p.1 ∧ ∀ j, (Q.L p).2 j = A.mulVec p.2 j

structure Base (x : Realized c) (d : Mesh) (R : ℝ) where
  frame : Rotor d R
  kit : Apparatus x
  internal : Hilbert
  extras : Split internal frame.body kit.equipment
  charges : Spectrum internal
  all : ∀ u v t, kit.A.bounded (forward c.hbar (c.length*t)) (extras.pair u v) =
    extras.pair (charges.bounded (forward 1 t) u) (frame.price.bounded (forward 1 t) v)
  unsituated : Hilbert
  localFrame : Split x.H internal unsituated
  placed : Unitary kit.H kit.H
  positions : kit.H.E → Pose → unsituated.E
  positionRep : ∀ u v, MemLp (positions u) 2 (volume.prod frame.μ) ∧
    ⟪u,v⟫_ℂ = ∫ a, ⟪positions u a,positions v a⟫_ℂ ∂volume.prod frame.μ
  transform : ∀ u v y, Integrable (frame.wave y) (volume.prod frame.μ) →
    positions (kit.split.pair u (extras.pair v y)) =ᵐ[volume.prod frame.μ] fun a =>
      (((∫ k : Space3, cis ⟪k,a.1⟫_ℝ * frame.wave y (k,a.2))/Real.sqrt ((2*Real.pi)^3))) •
        localFrame.pair u v
  relative : ∀ u v y, ∀ᵐ a ∂volume.prod frame.μ, ∀ Q, isRotation Q a.2 →
    let make := fun g => kit.split.pair g (extras.pair v y)
    positions (placed (make u)) a = positions (make (pose x a Q u)) a
  vacuum : internal.E
  norm : ‖vacuum‖ = 1
  install : Iso x.H kit.H
  supply : ∀ v, install v = placed (kit.split.pair v (extras.pair vacuum frame.initial))
end Driven

end BH
end QG.ScalarModel
