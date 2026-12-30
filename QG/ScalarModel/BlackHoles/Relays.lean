import QG.ScalarModel.BlackHoles.Drive

/-! Volume V · Optical modes, line transport, resonant chain, occupancy guard and bounded
counter. -/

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
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape} {D : Receiver t L P}
variable {E : Base x d R} {Y : Engine E} {z : Draw t} {M : Body.Assignment f p}
variable {A : Occupation B} {h : R ≥ A.first} {ε δ C : ℝ} {a : Load A i h d s₀ ε δ}
variable {G : Housing M d R s₀ C δ}

def projected (L : Route t) (u : t.Port) (q : ℝ) :=
  let w := packet L u q
  let v := ∑ j : Fin L.light.n, waveGram (L.light.V (ket j)) w • ket j
  L.light.V (L.light.Z.bounded (forward 1 (L.m q)) v)

def apertureWave (L : Route t) (u : t.Port) (q y : ℝ) (f : Wave) :=
  ∃ (k : ℝ → ℝ) (a : ℝ), 0 < a ∧
    positivePlateau k (y-0.3) (y-0.15) (y+0.15) (y+0.3) ∧
    let ψ := Bplus (projected L u q)
    unitWave f ∧ ∀ h, f h = a*L.slit.η h*
      (∫ x, k (x/Lw d R) * cis (-h*x) * ψ x)/Real.sqrt (2*Real.pi)

def nWave (x : Realized c) (H : Harmonics) (i : ModeIndex) (w : Wave) (n : ℕ)
    (v : x.H.E) :=
  (∀ m, m ≠ n → x.F.wave m (ordinary x v) =ᵐ[volume] 0) ∧
    ∀ᵐ k ∂volume, ∀ j, x.F.wave n (ordinary x v) k j =
      ∏ r, dilate c.length (mode H i w) (k r) (j r)

def embed (E : Base x d R) (v : x.H.E) (u : E.internal.E) :=
  E.placed (E.kit.split.pair v (E.extras.pair u E.frame.initial))

structure Relay (I : Instructions a z Y G L) (U : Lines Y D) where
  rail : t.Port → ℕ → ℕ → E.internal.E
  port : ∀ u n, rail u 0 n = I.ports.W u true true n
  price : ∀ u j, j ≤ relays d R → ∀ n : ℕ, n ≤ ⌊R^6⌋₊ →
    ‖rail u j n‖ = 1 ∧ E.charges.P {loan d.ζ R+n*Driven.price t u} (rail u j n) = rail u j n
  push : ∀ u j, ∀ q ∈ Set.Icc (I.chain u j).first (I.chain u j).last,
    ∀ n ≤ ⌊R^6⌋₊,
    let v := fun m => embed E x.o (rail u m n)
    ‖(I.chain u j).applied q (v j.val)-v (j.val+1)‖ ≤ δ
  send : ∀ u, ∀ q ∈ Set.Icc (I.launch u).first (I.launch u).last, ∃ f,
    apertureWave L u q 1 f ∧ ∀ n ≤ ⌈loan d.ζ R⌉₊, ∃ v,
    nWave x B.H (t.lineAt u) f n v ∧
    let V := fun j => rail u (relays d R) j
    ∃ k : ℂ, ‖k‖ = 1 ∧ ‖(I.launch u).applied q (embed E x.o (V n))-k • embed E v (V 0)‖ ≤ δ
  counter : Spectrum U.other
  blank : U.other.E
  none : ‖blank‖ = 1 ∧ counter.P {0} blank = blank
  digit : ℕ → U.other.E
  range : ∀ l ≤ s₀, ‖digit l‖ = 1 ∧ counter.P {(l:ℝ)} (digit l) = digit l
  guide : t.Port → ℝ → ℕ → U.guides.E
  counts : ∀ u q n, ‖guide u q n‖ = 1 ∧ (U.number u).P {(n:ℝ)} (guide u q n) = guide u q n
  axes : ∀ u q (c : ℂ), HasSum
    (fun n : ℕ => (c^n / Real.sqrt n.factorial) • guide u q n)
    (Real.exp (‖c‖^2/2) • U.modes u (c • detuned L u q 0) (guide u q 0))
  arrive : ∀ u, ∀ q ∈ Set.Icc (I.read u).first (I.read u).last, ∃ f,
    apertureWave L u q 4 f ∧
    ∀ l k : ℕ, l+k ≤ ⌈loan d.ζ R⌉₊ → ∀ m ≤ s₀, ∃ v w,
      let r := receive (t.freq u) s₀ ⌈loan d.ζ R⌉₊ (l,k,m)
      nWave x B.H (t.lineAt u) f l v ∧ nWave x B.H (t.lineAt u) f r.1 w ∧
        let enc := fun y a b => embed E y (U.system.pair (guide u q a) (digit b))
        ∃ c : ℂ, ‖c‖ = 1 ∧
          ‖(I.read u).applied q (enc v k m)-c • enc w r.2.1 r.2.2‖ ≤ δ
  adjust : ∀ u, ∀ q ∈ Set.Icc (portTime t u) (L.recv u), ∀ v w,
    optical L q v w →
    ∃ y z, nWave x B.H (t.lineAt u) (L.light.V v) 1 y ∧
      nWave x B.H (t.lineAt u) (L.light.V w) 1 z ∧
      ∃ g ∈ Set.Icc (0:ℝ) (C*⌈loan d.ζ R⌉₊*bandwidth R),
        let a := fun x => embed E x (rail u (relays d R) 0)
        ‖I.correction q (a y)-(a z+g • a y)‖ ≤ δ*‖v‖
end Driven

end BH
end QG.ScalarModel
