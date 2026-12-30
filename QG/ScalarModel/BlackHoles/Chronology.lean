import QG.ScalarModel.BlackHoles.Terminal

/-! Volume V · Coherent inverse at the end of the old tape and the maximum of the aggregate
record. -/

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
variable (Z : Sorted N A i h)

def individual {K H : Hilbert} (D : Iso Letters K) (Φ : Pull K H)
    (Z : Algebra H) (M : Algebra K) (ε : ℝ) :=
  (∀ B ∈ M, ‖B‖ ≤ 1 → ∃ U ∈ Z, ‖U‖ ≤ 1 ∧
    ∀ v, ‖v‖ ≤ 1 → |(ev (D v) (B-Φ U)).re| + |(ev (D v) (B-Φ U)).im| ≤ ε) ∧
  ∀ U ∈ Z, ‖U‖ ≤ 1 → ∃ B ∈ M, ‖B‖ ≤ 1 ∧ ∀ v, ‖v‖ ≤ 1 →
    ‖ev (D v) (B-Φ U)‖ ≤ ε

def clockEffect (Z : Sorted N A i h) (U : Op Z.K) :=
  (∃ S, MeasurableSet S ∧ U = Z.clock.P S) ∨ (∃ s, U = Z.seen s) ∨
    ∃ g : Four → Mat3 → Four × Mat3, ∀ s ∈ Z.settings, ∀ v,
      ∀ᵐ q ∂volume, ∀ᵐ a ∂(T.atKey s).frame.μ, ∀ᵐ b ∂(T.atKey s).frame.μ,
      Z.view s q a b (U v) = Z.view s (g q a).1 (g q a).2 b v

def binAlgebra (Z : Sorted N A i h) (s : Live B) (k : ℕ) :=
  let P := T.atKey s
  let M := generated {U | ∃ (j : Bin) (a : ℂ), j.2 > 0 ∧
    U = unitaryOp (x.F.D (a • wave c B.H P.d j (-(k:ℤ))))}
  {U | ∃ V ∈ M, U = Z.seen s * (Z.leg s true).pull V + ev x.o V • (1-Z.seen s)}

def oldWave (Z : Sorted N A i h) (j : Fin Z.tape.n) (t : ℝ) (G : BandPackets)
    (k : ℕ) (m : ModeIndex) :=
  let u := Z.tape.time j
  u = t-k*G.sep/R^2 ∧ ∀ s ∈ Z.settings,
    let P := T.atKey s
    ∃ V : Amp, V = dilate (length c R) (mode B.H m (bandWave G k)) ∧
      ∀ a : ℂ, ∃ M ∈ Z.tape.algebra {j}, ‖M‖ ≤ 1 ∧
        ∀ v, ‖v‖ ≤ 1 →
          let d := opens s.val - t*R^3
          let U := unitaryOp (x.F.D (a • freeFlight (-c.length*d) V))
          ‖ev (Z.branch s v) ((Z.leg s false).pull U-Z.order.pull M)‖ ≤ (period P.d)⁻¹

def historical (Z : Sorted N A i h) (s : Live B) :=
  generated {U | ∃ A, U = Z.seen s * (Z.leg s false).pull A}

def chronology (δ : ℝ) :=
  let old := Z.tape.algebra (Z.tape.through (Z.tape.time Z.lastOld))
  (∀ U, clockEffect Z U → ‖U‖ ≤ 1 →
    ∃ V ∈ Z.tape.algebra {Z.lastOld}, ‖V‖ ≤ 1 ∧ ∀ v, ‖v‖ ≤ 1 → ‖ev (Z.state v) (U-Z.order.pull V)‖ ≤ δ) ∧
  (∀ j, j < Z.lastOld → ∃ G k m, oldWave Z j (Z.tape.time Z.lastOld) G k m) ∧
  ∀ s ∈ Z.settings,
    (∀ U ∈ historical Z s, ‖U‖ ≤ 1 →
      ∃ V ∈ old, ‖V‖ ≤ 1 ∧ ∀ v, ‖v‖ ≤ 1 → ‖ev (Z.state v) (U-Z.order.pull V)‖ ≤ δ) ∧
    ∀ k < (T.atKey s).noSlots,
      individual Z.state Z.order.pull
        (Z.tape.algebra {Z.release s k}) (binAlgebra Z s k) δ

variable {s : Setting} (P : Opening B s)
def score : ℕ → ℕ → ℝ → ℝ
  | 0,m,b => if Real.log (dimension P.d m) < b then 1 else 0
  | n+1,m,b =>
    ∑' α : Word, let p := transition P.gates m α
                 p * score n (m-index α) (b-Real.log p)

structure Scores (Z : Sorted N A i h) where
  old : Live B → State x.H
  columns : ∀ s ∈ Z.settings, ∀ U,
    ev (Z.branch s (ket 0)) ((Z.leg s false).pull U) =
      Z.weight s (ket 0)*(old s).read U
  spectral : ∀ s, Diagonalizes (old s) (old s)

variable {Z} (S : Scores Z)
def Scores.prob (y : ℝ) :=
  ∑ s ∈ Z.settings, let P := T.atKey s
                    Z.weight s (ket 0) * ∑' j,
                      let u := wt (S.old s) j
                      u * score P (stepAt P R (origin B.Y i R) y) P.initial (-Real.log u)

def aggregate (ξ ε : ℝ) :=
  ∀ ρ : State Letters, ∀ τ, Reduced Z.Y.record.pull ρ τ →
    ∀ y, peak Z.Y.d τ Z.Y.last y (ξ*R) →
      |S.prob y-fraction F| ≤ ε ∧ peakRead (Z.Y.bit y) (S.prob y) ε

def terminalResults (Z : Sorted N A i h) (ε ξ γ δ C : ℝ) :=
  oneCollection Z ε δ C ∧ chronology Z δ ∧
    pageTests B.pair F i Z.Y R ε ξ 2 γ δ ∧
    (∃ S : Scores Z, aggregate S ξ ε) ∧
    ∀ y ∈ Set.Icc 0 Z.Y.last, γ ≤ Page.h B.pair F i y-capacity B.pair F i y →
      calibratesBit (Z.Y.bit y) Set.univ (R^(-2+ε))

theorem sameTerminal (Z : Sorted N A i h) (ε ξ γ δ C : ℝ)
    (p : terminalResults Z ε ξ γ δ C) (ρ : State Letters) (u v : ℝ)
    (hu : u ∈ Set.Icc 0 Z.Y.last) (hv : v ∈ Set.Icc 0 Z.Y.last) :
    ∃ τ, Reduced Z.Y.record.pull ρ τ ∧
      (∃ s, Z.Y.d.size τ (Z.tape.through u) s) ∧ ∃ t, Z.Y.d.size τ (Z.tape.through v) t :=
  commonState B.pair F i Z.Y R ε p.2.2.1.1 ρ u v hu hv

end IdleLaw

end BH
end QG.ScalarModel
