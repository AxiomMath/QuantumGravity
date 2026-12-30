import QG.ScalarModel.BlackHoles.Unpack

/-! Idle trials for Theorem 16(vii). Shared choices before all tests. One deployment per
radius with one set of terminal columns for each pulse. -/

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

structure Run (N : Link D L) (A : Occupation B) (h : R ≥ A.first) where
  balance : Balance N R
  calibration : unpackCalibration balance
  read : ∀ i, Sorted N A i h
  price : ∀ i, HistoryRead (read i)
  photos : ∀ i G, Photo G (read i)
  geometry : ∀ i, GeometryRead B i R
  free : Bool → Iso Letters x.H

variable (V : Run N A h)
def idleAt (i : Bool) (C C' ε ξ γ q : ℝ) (l k : ℕ) (S : Selection)
    (I : Band) (G : Smoother) (f : ℝ → ℝ) :=
  let Z := V.read i
  let δ := R^(-q)
  arrive (T := T) A i h δ ε ∧
  (∀ t ∈ Set.Icc (startTime B R) (C*R^3),
    orbit D A i h t δ k ∧ energyTest V.balance A i h t Z.col γ ε q C') ∧
  (∀ t ∈ Set.Icc Z.col (C*R^3), outgoing A i h (V.free i) t δ C' l k) ∧
  terminalResults Z ε ξ γ δ C' ∧
  (∀ y ∈ interior B.pair F i γ, shellReading A b i h y δ ε f) ∧
  momentumChange A i h γ ε ∧ watts (V.photos i G) V.balance S γ ε δ l ∧
  reflected Z γ ε δ I ∧ latePrice (V.price i) (V.geometry i) γ ε ∧
  lastSum (V.photos i G) V.balance (V.price i) q ε γ C'

def eyes (C C' ε ξ γ q : ℝ) (l : ℕ) (I : Zone b) (e : ℝ) :=
  ∃ (X : Eye T R C C' none) (X' : Eye T R C C' (some e)),
    X.small ε l ∧ X'.small ε l ∧
    ∀ i, pictures (V.read i) X ε q γ ξ ∧ pictures (V.read i) X' ε q γ ξ ∧
      ∀ y ∈ Set.Icc (pageDate B.pair F i-ξ) (extinction B.pair F i-γ),
        partnersAt X A p i h y ε (R^(-q)) I

def withDating (G : Smoother) (C C' ε ξ γ q : ℝ) (l : ℕ) :=
  ∃ X : Eye T R C C' none, X.small ε l ∧
    ∀ i, pictures (V.read i) X ε q γ ξ ∧
      ∃ a : Dating (V.read i),
        lastMass (V.photos i G) V.balance (V.price i) (V.geometry i) a l γ ε C ∧
        stress (V.photos i G) (V.price i) (V.geometry i) a X ε γ

def execute (N : Link D L) (A : Occupation B) :=
  ∃ r₀ : ℝ, ∃ lo : A.first ≤ r₀, ∃ runs : ∀ R, ∀ h : R ≥ r₀, Run N A (R := R) (lo.trans h),
    ∀ᶠ C in atTop,
      ∀ γ > (0:ℝ), ∀ G, ∀ I, ∀ S, ∀ l k, ∀ f : ℝ → ℝ, Continuous f →
      (∃ d, ∀ t, |f t| ≤ d) → ∀ U : Zone b, ∀ e ∈ Set.Ioo (0:ℝ) (1/25),
      ∃ C' > C+4, ∀ ε > (0:ℝ), ∃ ξ > (0:ℝ), ∀ q > (0:ℝ),
        ∀ᶠ R in atTop, ∀ h,
          let V := runs R h
          (∀ i, idleAt V i C C' ε ξ γ q l k S I G f) ∧
          eyes V C C' ε ξ γ q l U e ∧ withDating V G C C' ε ξ γ q l

def fieldOnly (N : Link D L) (A : Occupation B) (a : Inputs B) :=
  calibratedLabels a ∧ pressure B a ∧ exchange B.H F ∧
    shellFraction b ∈ Set.Ioo (0.3665:ℝ) 0.3675 ∧
    Hear A ∧ bothPressures B ∧ thin A p ∧ compareParts B ∧ execute N A

end IdleLaw

end BH
end QG.ScalarModel
