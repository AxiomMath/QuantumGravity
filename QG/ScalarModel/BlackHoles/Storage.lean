import QG.ScalarModel.BlackHoles.Axial

/-! Volume IV · Hard calibration, full factor receivers, two decoder scores and the strict
preopening interval. -/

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

def shoots (b : ℝ) :=
  ∃ p u : ℝ → ℝ, p 0 = 1 ∧ u 0 = 1 ∧ 2*u 1 = p 1 + p 1^(-7:ℤ) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < p t ∧
      HasDerivWithinAt p (u t/(2*b)) (Set.Icc 0 1) t ∧
      HasDerivWithinAt u (-3*t^2/(2*b*p t^7)) (Set.Icc 0 1) t

def dagger (b : ℝ) :=
  2*Real.exp (-(∫ t in (0:ℝ)..1, ((Real.sqrt (1-t+b^2*t^4/16))⁻¹-1)/t))

structure Radius where
  b : ℝ
  shot : IsLeast {t | t ∈ Set.Icc (0.5364:ℝ) 0.5366 ∧ shoots t} b
  limit : dagger b ∈ Set.Ioo (0.6247:ℝ) 0.6251

def inside (x : Realized c) (b : ℝ) := supportedLabels x (Metric.ball 0 (c.length*b))
def outside (x : Realized c) (b : ℝ) :=
  supportedLabels x {r | c.length*b < ‖r‖}

structure Sides (x : Realized c) (R : ℝ) where
  O : Hilbert
  Z : Hilbert
  divide : Split O Z x.H
  ordinary : OrdinarySplit x R divide

variable {H A : Hilbert}
def Sides.outer (p : Sides x R) := pullOp x.J.symm ∘ p.divide.left.pull
def Sides.inner (p : Sides x R) := pullOp x.J.symm ∘ p.divide.right.pull

def bestError (Φ : Pull A H) (M : Algebra H) :=
  sInf {δ | 0 ≤ δ ∧ RecoverOn Φ M δ}

def bellChance (Φ : Pull Qubit H) (M : Algebra H) :=
  sSup {p | ∃ (D : Channel H Qubit) (Q : Channel Qubit Qubit),
    Accessible M D.pull ∧ (∀ A, Q.pull A = Φ (D.pull A)) ∧
    ∃ v : Idle Qubit (Fin 2), ∃ h : ‖v‖ = 1, (∀ j, v j = (Real.sqrt 2)⁻¹ • ket j) ∧
      ∃ σ, Applies Q (Density.pure v h) σ ∧ p = (σ.read (InnerProductSpace.rankOne ℂ v v)).re}

def privateScore (Φ : Pull Qubit H) (M : Algebra H) (δ : ℝ) :=
  RestrictedPrivacy Φ M δ ∧ |bestError Φ M - 3/2| ≤ δ

def commonIsometry (U : Iso A H) (M : Algebra H) (δ : ℝ) :=
  ∃ (Z L : Hilbert) (J : Split A Z L) (D : Iso H L) (o : Z.E),
    Accessible M (isometry D ∘ J.left.pull) ∧ ‖o‖ = 1 ∧
    ∀ v, ‖v‖ ≤ 1 → ‖D (U v)-J.pair v o‖ ≤ δ

def calibratesBit (Φ : Pull Qubit H) (M : Algebra H) (δ : ℝ) :=
  ∃ (D : Channel H Qubit) (V : Unitary Qubit Qubit), Accessible M D.pull ∧
    ErrorLE (Φ ∘ D.pull ∘ pullOp V) (identityOp Qubit) δ

def preopen (B : BH.System w f J F) (i : Bool) (R gap : ℝ) :=
  Set.Icc (startTime B R) ((sourceEnd B.pair i-gap)*R^3)

def within (B : BH.System w f J F) (b : Radius) (i : Bool) (R t : ℝ) :=
  dagger b.b * means B i R t

def charges (B : BH.System w f J F) (i : Bool) (R t ε : ℝ) (U : Iso A x.H) :=
  let m := muLaw B.pair F i (min (t/R^3) (sourceEnd B.pair i))
  (∀ v, ‖v‖ = 1 →
    let ψ := ordinary x (U v)
    rms B.prices.hard ψ (R*m) (R*ε) ∧ rms (B.prices.travelling R) ψ (R*(1-m)) (R*ε)) ∧
    |S_hold B.wave (labels B i R) t| ≤ R*ε

def stores (P : Sides x R) (b : ℝ) (U : Iso Letters x.H) (bit : Iso Qubit x.H) (ε : ℝ) :=
  let δ := R^(-1+ε)
  let δ' := R^(-2+ε)
  let outsideTests := [Set.range P.outer,outside x b]
  (∀ M ∈ [Set.range P.inner,inside x b],
    commonIsometry U M δ ∧ calibratesBit (isometry bit) M δ') ∧
  ∀ M ∈ outsideTests, RestrictedPrivacy (isometry U) M δ ∧ privateScore (isometry bit) M δ

def Storage (A : Occupation B) (b : Radius) :=
  ∀ i, ∀ gap ∈ Set.Ioo (0:ℝ) (sourceEnd B.pair i), ∀ ε > (0:ℝ), ∀ᶠ R in atTop,
    ∀ h, ∃ P : Sides x R, ∀ t ∈ preopen B i R gap,
      let E := A.cols i R h
      charges B i R t ε (E.atTime t) ∧ stores P (within B b i R t) (E.atTime t) (E.bit t) ε

def smallRank {Z : Hilbert} (U : Iso A H) (Φ : Pull H Z) (logSize δ : ℝ) :=
  ∀ n : ℕ, 0 < n → Real.log n ≤ logSize → ∀ V : Iso (Dits n) Z, ∀ v, ‖v‖ = 1 →
    (ev (U v) (Φ (projector V))).re ≤ δ

def upperRank {Z : Hilbert} (U : Iso A H) (Φ : Pull H Z) (logSize δ : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ Real.log n ≤ logSize ∧ ∃ V : Iso (Dits n) Z, ∀ v, ‖v‖ = 1 →
    ‖U v - Φ (projector V) (U v)‖ ≤ δ

def typical (P : Sides x R) (U : Iso A x.H) (s ε δ : ℝ) :=
  upperRank U P.outer ((s+ε)*R^2) δ ∧ upperRank U P.inner ((s+ε)*R^2) δ ∧
    smallRank U P.outer ((s-ε)*R^2) δ ∧ smallRank U P.inner ((s-ε)*R^2) δ

theorem beforeOpening {t gap : ℝ} (B : BH.System w f J F) (h : t ∈ preopen B i R gap)
    (d : 0 < gap) (r : 0 < R) : t < sourceEnd B.pair i*R^3 :=
  h.2.trans_lt (mul_lt_mul_of_pos_right (sub_lt_self _ d) (by positivity))

end BH
end QG.ScalarModel
