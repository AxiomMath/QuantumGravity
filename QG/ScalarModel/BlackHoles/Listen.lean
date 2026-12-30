import QG.ScalarModel.BlackHoles.Recoil

/-! Volume V · Post-opening thermometry including repeated partial waves at unequal
distances, nonorthogonal moments and physical access. -/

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

def shell (x : Realized c) (a b : ℝ) :=
  supportedLabels x {y | ‖y‖ ∈ Set.Ioo (c.length*a) (c.length*b)}

variable {n : ℕ}
structure Ear (n : ℕ) where
  time : ℝ
  y : ℝ
  dist : Fin n → ℝ
  line : Fin n → ModeIndex
  form : Fin n → Wave

def listening (d : ℝ → Ear n) (a : Pair J) (F : Barrier) (i : Bool) :=
  ∃ δ > (0:ℝ), ∃ L : Finset ModeIndex, ∃ I : Band, ∃ C : ℕ → ℝ,
    (∀ᶠ R in atTop, (d R).y ∈ interior a F i δ ∧ ∀ j, (d R).line j ∈ L ∧
      (d R).dist j ∈ Set.Icc (R^(7/4:ℝ)) (4*R^2) ∧ localized ((d R).form j) I ∧
      ∀ l k, ‖iteratedDeriv l ((d R).form j) k‖ ≤ C l) ∧
    ∀ j, Tendsto (fun R => ((d R).time-(d R).dist j)/R^3-(d R).y) atTop (𝓝 0)

variable (d : Ear n)
def sounded (c : Constants) (H : Harmonics) (R : ℝ) (j : Fin n) :=
  dilate (length c R) (mode H (d.line j) fun k => cis (-d.dist j*k/R)*d.form j k)
def heard (F : Barrier) (R z : ℝ) : MatrixN n :=
  fun i j => if d.line i = d.line j then
    ∫ k in Set.Ioi (0:ℝ), cis (k*(d.dist j-d.dist i)/R)*d.form i k*conj (d.form j k)*
      occupation F (d.line i) (z*k) else 0

def gramCircular (g : Fin n → Amp) (N : MatrixN n) (z : Phases n) :=
  Real.exp (-(normAmp (linearAxis g z))^2/2 - (∑ i, ∑ j, (z i*conj (z j)*N i j).re)/2)

def compactMeasurement (V : Iso Letters x.H) (g : Fin n → Amp) (R ε : ℝ) (k : ℕ) :=
  let M := generated (Set.range (characteristicRead w true g))
  let A := shell x (R^(3/2:ℝ)) (6*R^2)
  ∃ E : Channel x.H x.H, (∀ P ∈ M, E.pull P ∈ A) ∧
    restrictedError (isometry V ∘ E.pull) (isometry V ∘ pullOp x.J.symm) M ε ∧
    (∀ P ∈ M, ‖P‖ ≤ 1 → ‖ev x.o (E.pull P)-ev x.o P‖ ≤ ε) ∧
    ∀ z : Phases n, ‖z‖ ≤ 1 →
      let D := w.freeΦ (linearAxis g z)
      let C := D.bounded (fun r => ↑((min (R^5) (max (-(R^5)) r))^k))
      ∀ v, ‖v‖ = 1 →
        |(ev (V v) (E.pull C)).re-(∫ r, r^k ∂D.law (ordinary x (V v)))| ≤ ε

def Hear (A : Occupation B) :=
  ∀ i n (d : ℝ → Ear n), listening d B.pair F i →
  ∀ k, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ h : R ≥ A.first,
    let V := actualAt A i h (d R).time
    let g := sounded (d R) c B.H R
    let N := heard (d R) F R (z B.pair F i (d R).y)
    compactMeasurement (w := w) V g R ε k ∧
    ((∀ j l, pairAmp (g j) (g l) = if j = l then 1 else 0) → thermalTest w g N V k ε) ∧
    ∀ z : Phases n, ‖z‖ ≤ 1 → ∀ v, ‖v‖ = 1 →
      let μ := (w.freeΦ (linearAxis g z)).law (ordinary x (V v))
      Integrable (fun a => a^k) μ ∧
      ‖Complex.I^k*(∫ a, a^k ∂μ) - iteratedDeriv k (fun t : ℝ => gramCircular g N (t • z)) 0‖ ≤ ε

end IdleLaw

end BH
end QG.ScalarModel
