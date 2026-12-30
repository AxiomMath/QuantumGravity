import QG.ScalarModel.BlackHoles.Dating

/-! Volume V · The pressure rule after dating. Probabilities multiply the equilibrium
subtraction only. Both ways of observing radiation entropy. -/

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
variable (O : HistoryRead Z) (U : GeometryRead B i R)

variable (J₀ : Dating Z)
def linesOf (D : Late.Data F) :=
  ∃ f : Fin D.lines.length ↪ Live B × Bin,
    (∀ l, let s := (f l).1
          let j := (f l).2
          s ∈ Z.settings ∧ j ∈ (T.atKey s).gates.slots.I (T.atKey s).initial ∧
            (D.lines.get l).i = j.1 ∧ (D.lines.get l).j = j.2 ∧
            (D.lines.get l).scale = s.val.2.1 ∧ (D.lines.get l).mass = Z.weight s (ket 0) ∧
            (D.lines.get l).gap = spacing s.val ∧
            (D.lines.get l).flux = contemporary P J₀ s j) ∧
    ∀ s ∈ Z.settings, ∀ j ∈ (T.atKey s).gates.slots.I (T.atKey s).initial, (s,j) ∈ Set.range f

variable {C C' : ℝ} (X : Eye T R C C' none)
def areaSum (Z : Sorted N A i h) (r : ℝ → ℝ) (ε : ℝ) :=
  ∀ t ∈ Set.Icc (Late.t₀ R) (C*R^3),
    let y := t/R^3
    let a := Late.area r t/4
    let c := capacity B.pair F i y
    let e := c+curve B.pair F i y
    ∃ u v, received (Z.Y.record.pull ∘ Z.Y.d.past y) (stateAt 0) u ∧
      received (onSurface X A i h t) (stateAt 0) v ∧
      |a/R^2-c| ≤ ε ∧ |(a+u)/R^2-e| ≤ ε ∧ |(a+v)/R^2-e| ≤ ε

def compareParts (B : BH.System w f J F) :=
  ∀ i, let a := B.pair
       let e := pageDate a F i
       let s := fun y => capacity a F i y + curve a F i y
       StrictMonoOn s (Set.Icc 0 e) ∧ StrictAntiOn s (Set.Icc e (extinction a F i)) ∧
       ∀ y ∈ Set.Icc e (extinction a F i), s y = 2*capacity a F i y

def stress (ε γ : ℝ) :=
  ∃ (j : Late.Shell b) (D : Late.Data F) (H : Late.Mean j D U) (r : ℝ → ℝ)
      (φ : ℝ → ℝ) (e : ℝ) (c₀ : ℝ),
    Late.innerCalibration j D U ε ∧ j.floor = Real.log R ∧ j.β = J₀.join ∧
    D.M = balanceMass P O U J₀ ∧ D.power = supplied P O U J₀ ∧
    linesOf P J₀ D ∧ e ∈ Set.Ioo 0 ε ∧ step φ 1 2 ∧
    (∀ t, D.on t = φ ((t/R^3-sourceEnd B.pair i)/e) * φ (D.M t/(J₀.θ*R)-2)) ∧
    Late.calibratedLimit B.designs c₀ ∧
    (∀ t ≥ Late.t₀ R, ∀ a ≥ (0:ℝ), |H.N (t,a)-1| ≤ R^(-2+ε)) ∧
    Late.shrink H r true D.power ε γ ∧
    (∀ y, Late.interior B.pair F i true γ y → Late.correctionRate j D U r (R^3*y) c₀ ε) ∧
    AntitoneOn (Late.area r) (Set.Ici (Late.t₀ R)) ∧ areaSum X Z r ε

end IdleLaw

end BH
end QG.ScalarModel
