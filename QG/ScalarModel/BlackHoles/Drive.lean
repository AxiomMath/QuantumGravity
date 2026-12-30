import QG.ScalarModel.BlackHoles.Guides

/-! Volume V · Positive pulses, available sectors, arming and return of the loan. Controls
in the apparatus frame. -/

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
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable (t : Schedule F d R s₀)

variable {t} {L : Route t} {P : Tape} {D : Receiver t L P}
variable {E : Base x d R} {Y : Engine E} {z : Draw t} {M : Body.Assignment f p}
variable {A : Occupation B} {h : R ≥ A.first} {ε δ C : ℝ}

structure Pulse (K : Hilbert) where
  first : ℝ
  last : ℝ
  inside : first < last
  shape : ℝ → ℝ
  envelope : smoothDensity shape first last
  Z : ℝ → Spectrum K
  branch : ∀ q, (Z q).P (Set.Icc 0 (2*Real.pi)) = 1

variable {K : Hilbert} (g : Pulse K)
def Pulse.op (q : ℝ) :=
  g.shape q • (g.Z q).bounded fun b => ↑(min (2*Real.pi) (max 0 b))
def Pulse.applied (q : ℝ) := (g.Z q).bounded (forward 1 1)
def Pulse.window (a b : ℝ) := a ≤ g.first ∧ g.last ≤ b

/-- m is the auxiliary port number. The arming and loan bits have
independent values. Their energy is included in the internal generator. -/
structure Ports (E : Base x d R) (t : Schedule F d R s₀) where
  W : t.Port → Bool → Bool → ℕ → E.internal.E
  columns : ∀ u a b m c e n,
    ⟪W u a b m,W u c e n⟫_ℂ = if a=c ∧ b=e ∧ m=n then 1 else 0
  energy : ∀ u a b (n : ℕ), E.charges.P {n*price t u + if b then loan d.ζ R else 0}
    (W u a b n) = W u a b n
  stock : ∀ u, W u false true 0 = E.vacuum

variable (G : Housing M d R s₀ C δ) (T : Ports E t)
def bodyPort (u : t.Port) (s j m : ℕ) :=
  if hj : j < Driven.D d R s then
    E.placed (E.kit.split.pair (x.J (G.V s (ket ⟨j,hj⟩) x.o))
      (E.extras.pair (T.W u true (decide (boost d R s = 0)) m) E.frame.initial))
  else 0

def contactDrive (u : t.Port) (z : Draw t) (g₁ g₂ : Pulse E.kit.H) :=
  ∀ s ≤ s₀, ∀ j : Fin (Driven.D d R s),
    let v := fun r => bodyPort G T u s r 0
    (∀ q ∈ Set.Icc g₁.first g₁.last,
      ‖g₁.applied q (v j.val) - ∑ k, mixer t u z s k j • v k.val‖ ≤ δ) ∧
    ∀ m ≤ s₀, ∀ q ∈ Set.Icc g₂.first g₂.last,
      let emit := fun k =>
        let s' := s+t.freq u*m-t.freq u*k
        (contact t u s j.val m k * phase t u z k) • bodyPort G T u s' j.val k
      ‖g₂.applied q (bodyPort G T u s j.val m) -
        (if s₀ < s+t.freq u*m then bodyPort G T u s j.val m
         else ∑ k ∈ Finset.range (s₀+1), emit k)‖ ≤ δ

def repay (g : Pulse E.kit.H) :=
  ∀ u, ∀ q ∈ Set.Icc g.first g.last,
    let v := E.placed (E.kit.split.pair x.o
      (E.extras.pair (T.W u true true 0) E.frame.initial))
    let y := bodyPort G T u 0 0 0
    ‖g.applied q y-v‖ ≤ δ ∧ ‖g.applied q v-y‖ ≤ δ ∧
      ‖g.applied q (E.install x.o)-E.install x.o‖ ≤ δ

variable (a : Load A i h d s₀ ε δ)
def rowPulse (g : Pulse E.kit.H) :=
  g.window (loadTime R) (loadTime R+R^(-7/8:ℝ)) ∧
    ∃ v₀, (∀ u w, ⟪a.frame.divide.pair u w,x.o⟫_ℂ =
        ⟪u,v₀⟫_ℂ*⟪a.frame.divide.pair v₀ w,x.o⟫_ℂ) ∧ ‖v₀‖ = 1 ∧
    ∀ q ∈ Set.Icc g.first g.last, ∀ j : Fin a.rem,
      let v := x.J (a.frame.divide.pair v₀ (a.P (ket j)))
      let v' := x.J (G.V s₀ (a.W (ket j)) x.o)
      let y := g.applied q (E.install v)
      ∃ α : ℂ, ‖α‖ = 1 ∧ ‖y-α • E.install v'‖ ≤ ε

structure Instructions (a : Load A i h d s₀ ε δ) (z : Draw t) (Y : Engine E)
    (G : Housing M d R s₀ C δ) (L : Route t) where
  ports : Ports E t
  move : Pulse E.kit.H
  guides : Pulse E.kit.H
  reset : Pulse E.kit.H
  mix : t.Port → Pulse E.kit.H
  emit : t.Port → Pulse E.kit.H
  chain : t.Port → Fin (relays d R) → Pulse E.kit.H
  launch : t.Port → Pulse E.kit.H
  read : t.Port → Pulse E.kit.H
  row : rowPulse G a move
  begin : guides.window (loadTime R+1) (loadTime R+2)
  timing : ∀ u,
    let start := t.date u - τ₀ d*R/t.slots
    (mix u).window start (emit u).first ∧ (emit u).last = t.date u ∧
    (∀ j, (chain u j).window (t.date u) (portTime t u)) ∧
    (launch u).last = portTime t u ∧ (read u).last = L.recv u ∧ L.recv u ≤ reset.first
  contact : ∀ u, contactDrive G ports u z (mix u) (emit u)
  final : repay G ports reset ∧ reset.last ≤ Y.stop
  correction : ℝ → Op E.kit.H
  size : ∀ q, 0 ≤ correction q ∧
    ‖correction q‖ ≤ C*(loan d.ζ R^(-3/2:ℝ)+⌈loan d.ζ R⌉₊*bandwidth R)
  commands : ∀ q, Y.schedule q =
    move.op q + guides.op q + reset.op q + correction q +
      ∑ u, ((mix u).op q + (emit u).op q + (launch u).op q + (read u).op q + ∑ j, (chain u j).op q)
end Driven

end BH
end QG.ScalarModel
