import QG.ScalarModel.BlackHoles.Carrier

/-! Volume V · Coexisting old and new waves, absolute Fourier signs, shared embedding of
the occupied old column. -/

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

def speedCut (χ : ℝ → ℝ) (I : Set ℝ) (Q : Wave → Wave) :=
  let integral := fun f g : Wave =>
    let B := fun w : Wave => Driven.Bplus (fun h => χ h*w h)
    ∫ v in I, conj (B f v)*B g v
  let valid := fun f : Wave => MemLp f 2 volume ∧ ∀ᵐ h ∂volume, h ≤ 0 → f h = 0
  (∀ f, valid f → valid (Q f) ∧ Q (Q f) =ᵐ[volume] Q f ∧
    ∀ g, valid g → waveGram f (Q g) = waveGram (Q f) g ∧ integral f (Q g) = integral (Q f) g) ∧
    ∀ f, valid f → (waveGram (Q f) (Q f)).re ≤ 2*(integral (Q f) (Q f)).re ∧
      (let z := f-Q f
       (¬z =ᵐ[volume] 0) → 2*(integral z z).re < (waveGram z z).re)

def propagate (q : ℝ) (f : Wave) : Wave := fun h => cis (-q*h)*f h
def separate (Q : Wave → Wave) (b : ℝ) (f g : Wave) :=
  propagate b (Q (propagate (-b) (f-g))) + g

variable {s : Setting} {d : Mesh s}
structure Combine (x : Realized c) (H : Harmonics) (s : Setting) where
  χ : ℝ → ℝ
  taper : positiveBand (fun k => ↑(χ k)) ∧ ∀ k, χ k ∈ Set.Icc 0 1
  Q : Wave → Wave
  delayed : speedCut χ (Set.Ioi (r s.1^(9/4:ℝ))) Q
  L : ℝ → Amp → Amp → Amp
  radial : ∀ b i f g, positiveBand f → positiveBand g →
    let w := fun a => dilate c.length (mode H i a)
    L b (w f) (w g) =ᵐ[volume] w (separate Q b f g)
  total : Hilbert
  joint : Split x.H x.H total
  mix : ℝ → Between total x.H
  Γ : ∀ b, ‖mix b‖ ≤ 1 ∧ ∀ f g, Amplitude f → Amplitude g →
    mix b (joint.pair (x.F.expVec f) (x.F.expVec g)) = x.F.expVec (L b f g)

def oldEnergy (s : Setting) (h : ℝ) := if outerBand s.2.1 h then h else 0
def ageing (s : Setting) (h : ℝ) (χ : ℝ → ℝ) :=
  Driven.positivePlateau χ (4*r s.1*h) (8*r s.1*h) (r s.1^4/2) (r s.1^4)

def recoilPhase (u η : ℝ) (X P : Space3) := cis (-(η*u+⟪P,X⟫_ℝ))/(2*Real.pi)^2
def recoilFourier {H : Hilbert} (g : Four → H.E) (η : ℝ) (P : Space3) :=
  ∫ q, recoilPhase q.1 η q.2 P • g q

def restore (x : Realized c) (t : ℝ) (X : Space3) :=
  x.F.charge.bounded (fun p => forward 1 t (p.1/c.mass) * cis (-⟪X,p.2⟫_ℝ/c.mass))

structure Opening (B : BH.System w f J F) (s : Setting) where
  d : Mesh s
  initial : ℕ
  starting : initial = entry d B
  gates : Gates F d
  walk : Walk x B.H gates
  trace : ∀ m, main d m ∨ lowRange d m →
    traceLaw gates m (Real.exp (-length₂ s/d.C))
  orient : ℕ
  frame : Frames s orient (dimension d initial)
  resolution : (∫ g, angle g^2*frame.χ g^2 ∂frame.μ) ≤ d.C/(Jp s:ℝ)^2
  join : Combine x B.H s
  packed : Packed s
  image : Shape41 → Order
  patches : ∀ j l, ∀ y ∈ tsupport (packed.digit j l), ∀ P, ‖P‖ ≤ r s.1^(3/4:ℝ) →
    ∀ ζ ∈ Set.Icc (reserve s/2) (2*reserve s), ∀ G, spinFrame G →
    ∃ k, polygon s P 0 ζ G k (image y)
  radial : ℝ → ℝ
  guard : ageing s (B.clock.s.h s.1) radial
  turn : ℝ → ℝ
  shape : step turn (Real.pi/2) (3*Real.pi/2)
  χ : ℝ → ℝ
  ramp : step χ 0 1
  noSlots : ℕ
  terminal : ∀ i, ∀ n ≥ noSlots,
    let u := walk.body initial i x.o
    ‖(1-projector walk.empty) (walk.U^[n] u)‖ ≤ r s.1^(-Real.log (Real.log (r s.1)))

def gamma (P : Opening B s) (u : ℝ) :=
  Real.pi/2 * P.χ (1+(u-opens s)/Real.sqrt (r s.1))
def stepAt (P : Opening B s) (R u y : ℝ) :=
  ⌊max (R^3*y-u-opens s) 0 / period P.d⌋₊
def date (P : Opening B s) (u : ℝ) (k : ℕ) :=
  u+opens s+k*period P.d
end IdleLaw

end BH
end QG.ScalarModel
