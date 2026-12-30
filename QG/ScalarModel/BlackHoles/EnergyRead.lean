import QG.ScalarModel.BlackHoles.Emission

/-! Volume V · Single-surface simultaneous charge dilation and a separate actual-frequency
test. All quantities are dimensionless. -/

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
variable {T : Table B} (D : Placement Y T) {A : Occupation B} {h : R ≥ A.first}

variable {D} {L : Chart D} (N : Link D L)
def interior (a : Pair J) (F : Barrier) (i : Bool) (δ : ℝ) :=
  Set.Icc (sourceEnd a i+δ) (extinction a F i-δ)

def uses (x : Realized c) (R : ℝ) (v : x.H.E) (S : Set Four) :=
  ∑' n, ∫ k : Shell n, ∑ j, if goodClock c R k j ∧
    (carrierE c R k j,carrierP c R k j) ∈ S then ‖x.F.wave n v k j‖^2 else 0

def squares {H : Hilbert} (A : Op H) (v : H.E) (m : ℝ) :=
  ‖A v - m • v‖

def appliedCharge {K : Hilbert} (V : Iso x.H K) (u : x.H.E) (Z : Op K) (P : Op K) (δ : ℝ) :=
  ∃ y, Graph x.D.energy.operator u y ∧
    ‖P (Z (V (ordinary x u)) - (c.mass)⁻¹ • V (ordinary x y))‖ ≤ δ

def projectBetween {H : Hilbert} (A P : Op H) (b : ℝ) :=
  IsSelfAdjoint A ∧ 0 ≤ A ∧ A*P = A ∧ ‖A‖ ≤ b

def levelWeight {s : Setting} {P : Opening B s} (G : PolygonRead P) (v : x.H.E)
    (m : ℕ) (S : Set Four) :=
  ∑' z : Slot, if z.amount = m then
    ∫ g, ∫ h, ∫ k, ∫ ζ, ∫ y, if (ζ,k) ∈ S then ‖G.view z g h k ζ y v‖^2 else 0
       ∂volume ∂volume ∂volume ∂P.frame.μ ∂P.frame.μ else 0

structure Balance (N : Link D L) (R : ℝ) where
  H : Hilbert
  V : Iso x.H H
  before : Op H
  atom : Live B → ℕ → Op H
  after : Op H
  alternatives : Body.project before ∧ Body.project after ∧ before*after = 0 ∧
    (∀ l m, Body.project (atom l m)) ∧
    ∀ v, HasSum (fun l => ∑' m, atom l m v) (after v)
  clock : Spectral H Four
  follows : ∀ s m, ∀ S, MeasurableSet S → Commute (atom s m) (clock.P S) ∧
    ∀ v, (N.image s).focus v = v →
      ‖clock.P S (atom s m (V v))‖^2 = levelWeight (N.image s) v m S
  ζ : Op H
  actual : ζ = clock.bounded (fun y => ↑(max 0 (min (R^5) y.1))) * after
  η : Op H
  level : Op H
  hard : Op H
  old : Op H
  waves : Op H
  grid : Op H
  read : (∀ U ∈ [η,level,waves,grid,ζ], projectBetween U after (R^5)) ∧
    (∀ U ∈ [hard,old], projectBetween U before (R^5)) ∧
    ∀ U ∈ [η,level,hard,old,waves], ∀ T ∈ [η,level,hard,old,waves], Commute U T
  assigned : ∀ s m, level * atom s m = bodyPrice (T.atKey s) m • atom s m ∧
    ‖(η-ζ)*atom s m‖ ≤ 2*r s.val.1^(-1/2:ℝ) ∧
    (m = 0 → (η-ζ)*atom s m = 0)
  original : ∀ v, before (V v) = V v →
    hard (V v) = V (B.prices.hard.bounded (fun y => ↑(min (R^5) (max 0 y))) v) ∧
    old (V v) = V ((B.prices.travelling R).bounded (fun y => ↑(min (R^5) (max 0 y))) v)
  empty : Op H
  released : ∀ v, HasSum (fun s => atom s 0 v) (empty v)
  onEmpty : ∀ v, empty (V v) = V v →
    (waves+ζ) (V v) = V (x.F.energy.bounded (fun y => ↑(min (R^5) (max 0 (y/c.mass)))) v)
  vacancy : ∀ n, ∀ v, (∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 → goodClock c R k j) →
    (∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0) → before (V v) = 0

variable {N} (E : Balance N R)
def Balance.sum := E.hard + E.old + E.level + E.η + E.waves
def Balance.left := E.hard + E.level + E.ζ * (E.after-E.empty)
def Balance.sent := E.old + E.waves + E.ζ * E.empty

def energyTest (A : Occupation B) (i : Bool) (h : R ≥ A.first) (t tcol δ ε q C : ℝ) :=
  let y := t/R^3
  let a := B.pair
  let late := tcol ≤ t
  ∀ v, ‖v‖ = 1 →
    let u := actualAt A i h t v
    let w := E.V (ordinary x u)
    ‖(1-E.before-E.after) w‖ ≤ R^(-q) ∧
    appliedCharge E.V u E.sum 1 (if late then R^(-q) else (Real.log R)^(-2+ε)) ∧
    appliedCharge E.V u (E.hard+E.old+E.level+E.ζ+E.waves) 1
      (if late then R^(-q) else (Real.log R)^(-2+ε)+4*R^(-1/2:ℝ)) ∧
    squares E.left w (R*z a F i y) + squares E.sent w (R*(1-z a F i y)) ≤ ε*R ∧
    appliedCharge E.V u (E.level+E.η+E.grid) (E.after-E.empty)
      (if y ∈ interior a F i δ then C/(R*Real.log R^2) else R^(-1/2+ε)) ∧
    (∫⁻ p, ENNReal.ofReal ‖p.2‖^2 ∂E.clock.law (E.after w)) ≤
      ENNReal.ofReal ((if y ∈ interior a F i δ then R^ε else R^(2/5+ε))^2) ∧
    (late → ‖(1-E.empty) w‖ ≤ R^(-q))

theorem once (v : E.H.E) (h : E.empty v = v) :
    E.sent v = E.old v + E.waves v + E.ζ v := by
  simp [Balance.sent, h]

end IdleLaw

end BH
end QG.ScalarModel
