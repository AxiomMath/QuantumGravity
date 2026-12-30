import QG.ScalarModel.BlackHoles.Echo

/-! Volume V · Positive optical pushforward of the phase-restored old field, measured last
carrier and energy closure. -/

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
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} {D : Placement Y T} {A : Occupation B} {h : R ≥ A.first}
variable {L : Chart D} {N : Link D L}
variable {G : Smoother} {Z : Sorted N A i h} (P : Photo G Z) (E : Balance N R)

def retime (B : BH.System w f J F) (s : Live B) (O : Optics B.travel (tag s.val))
    (a d : ℝ) :=
  let m := M (tag s.val)
  a + m*O.coordinate (opens s.val/m) ((opens s.val-d)/m)

def oldForm (B : BH.System w f J F) (s : Live B) (O : Optics B.travel (tag s.val))
    (I : Finset ModeIndex) (R a : ℝ) (S : Set ℝ) (f g : Amp) :=
  let v := fun i h d => phAxis c B.H i (Set.Icc (R^(-3:ℤ)) (R^2)) h (opens s.val-d)
  ∑ i ∈ I, ∫ d in {d | retime B s O a d ∈ S}, conj (v i f d) * v i g d

structure HistoryRead (Z : Sorted N A i h) where
  optics : ∀ s : Live B, Optics B.travel (tag s.val)
  path : ∀ s, lossless (optics s)
  lines : Finset ModeIndex
  all : ∀ j : ModeIndex, (j.degree:ℝ) ≤ R^(1/16:ℝ) → j ∈ lines
  density : Live B → Letters.E → ℝ → ℝ → ℝ
  positive : ∀ s v u t, 0 ≤ density s v u t
  restore : ∀ s ∈ Z.settings, ∀ S, MeasurableSet S → ∀ a,
    ∃ Q, quadratic x ⌈R^5⌉₊ (oldForm B s (optics s) lines R a S) Q ∧
      ∀ v, ∫ t in S, density s v a t =
        ∫ X, ∫ g, ∫ h, (ev (Z.view s (a,X) g h (Z.state v))
          ((T.atKey s).join.joint.left.pull Q)).re
          ∂(T.atKey s).frame.μ ∂(T.atKey s).frame.μ ∂volume
  clock : Live B → ℕ → Letters.E → ℝ
  assigned : ∀ s ∈ Z.settings, ∀ a v,
    let u := ordinary x (actualAt A i h Z.col v)
    let X := N.image s
    clock s a v =
      ∑ j : Fin 3, ∫ g, ∫ h, ∫ k, ∫ ζ, ∫ y,
        ζ*‖X.view (.departed j (some a)) g h k ζ y (X.focus u)‖^2
        ∂volume ∂volume ∂volume ∂(T.atKey s).frame.μ ∂(T.atKey s).frame.μ

variable (O : HistoryRead Z)
def oldFlux (v : Letters.E) (t : ℝ) := ∑ s ∈ Z.settings, ∫ a, O.density s v a t
def lastEnergy (v : Letters.E) := ∑ s ∈ Z.settings, ∑ a ∈ Finset.range (T.atKey s).noSlots,
  O.clock s a v
def newActual (Z : Sorted N A i h) (v : Letters.E) :=
  ∑ s ∈ Z.settings, Z.mean s v true
    (x.F.energy.bounded fun a => ↑(min (R^5) (max 0 (a/c.mass))))
def inputEnergy (A : Occupation B) (i : Bool) (h : R ≥ A.first) (v : Letters.E) :=
  measuredEnergy x ((A.cols i R h).enter v)

def lastSum (q ε d C : ℝ) :=
  ∀ v, ‖v‖ = 1 →
    let mg := signal P v (fun s _ => entryPrice s T)
    let m := inputEnergy A i h v
    let u := lastEnergy O v
    let e := ∫ t, oldFlux O v t
    let entry := ∑ s ∈ Z.settings, Z.weight s v * entryPrice s T
    Integrable (oldFlux O v) ∧
    |mg-entry| + |e+mg+u-m| + |newActual Z v-entry| +
      |e+newActual Z v+u-m| ≤ R^(-q) ∧
    |u*Real.sqrt (Real.log R)/R-1| ≤ ε ∧
    ∀ y ∈ interior B.pair F i d,
      let x₀ := E.V (ordinary x (actualAt A i h (R^3*y) v))
      |(ev x₀ E.ζ).re-u| ≤ C*R^(-1/2:ℝ) ∧ |(ev x₀ E.η).re-u| ≤ C/(R*Real.log R^2)

def clipped (B : BH.System w f J F) (t : ℝ) (l : Tag) :=
  if h : valid B.clock.s l then
    let A := B.wave.value l h
    M l-(∫ u in (0:ℝ)..max 0 (min (last l) (age l t)),
      accepted (B.designs.design l.1) (ρ A.h u))/M l
  else 0

def latePrice (U : GeometryRead B i R) (d ε : ℝ) :=
  let m := inputEnergy A i h (ket 0)
  let left := fun t => m - ∫ v in Set.Iic (max t (W R)), oldFlux O (ket 0) v
  (∀ t ∈ Set.Icc (startTime B R) (Late.t₀ R),
    |left t-U.ret t| ≤ R^(-3/2+ε)) ∧
  (∀ t ≥ Late.t₀ R, |left t-expect (labels B i R) (clipped B t)| ≤ R^(-1/2+ε)) ∧
  ∀ y ∈ Set.Icc d (sourceEnd B.pair i-d),
    |R^2*oldFlux O (ket 0) (R^3*y)-alpha F/(z B.pair F i y)^2| ≤ ε

end IdleLaw

end BH
end QG.ScalarModel
