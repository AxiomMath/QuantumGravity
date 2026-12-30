import QG.ScalarModel.BlackHoles.AngularSamples

/-! Conditions for Theorem 12. Geometry, transit and terminal charge tests on the two bare
loads. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable {k : HighClock x f J} {E : Exhaustion F}
def inverseAccess (Y : Analysis w a k) (i : Bool) :=
  let read := activation k.s
  ∃ (K H : Hilbert) (J : Split x.H K H) (z : K.E) (P : Spectral H Tag)
    (flag : Op H) (U : ℝ → ℝ → Unitary H H),
    ‖z‖ = 1 ∧ IsSelfAdjoint flag ∧ flag*flag = flag ∧
    (∀ D, MeasurableSet D → Commute flag (P.P D)) ∧
    (∀ R v, U R 0 v = v ∧ Continuous (fun t => U R t v)) ∧
    (∀ᶠ R in atTop, ∀ v, Y.μ (read R) v = P.law (flag (U R 1 (J.pair v z)))) ∧
    ∃ C > (0:ℝ), ∀ᶠ R in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      let v := actual a w i R (read R)
      ∃ σ : State x.H, (∀ A, σ.read A = ev (U R t (J.pair v z)) (J.left.pull A)) ∧
        MeanBound σ x.D.energy (C*R*c.mass)

structure System (w : Field x) (f : Factors x) (J : ℝ) (F : Barrier) where
  pair : Pair J
  H : Harmonics
  prior : ∃ (D : Set Shape) (A : Atlas D J), CompactShapes D ∧ RegularTests w F H A ∧
    ∃ h : pair.width ∈ Set.Ioo 0 A.d, ∃ C : pair.C = A.C,
    ∀ i, ∃ hP : pair.P i ∈ D, C ▸ pair.ref i = A.ref pair.width h (pair.P i) hP
  prices : Charges x
  clock : HighClock x f J
  Y : Analysis w pair clock
  selected : Concentration Y
  receiver : ∀ i, inverseAccess Y i
  designs : Exhaustion F
  wave : Responses designs clock.s
  travel : Travel designs clock.s
  timing : ∀ l, valid clock.s l → ∃ y : Optics travel l, lossless y

variable (B : BH.System w f J F)
def startTime := activation B.clock.s
def input (i : Bool) (R : ℝ) := pulse B.pair w i R
def means (i : Bool) (R : ℝ) := hardMean x B.prices (input B i R)
def labels (i : Bool) (R : ℝ) := weights B.Y i R
abbrev GeometryRead (i : Bool) (R : ℝ) :=
  Reading B.wave (labels B i R) R (startTime B R) B.pair.d (means B i R)

def transit (i : Bool) (R ε q : ℝ) (U : GeometryRead B i R) :=
  let μ := labels B i R
  let W := B.wave
  let lastTime := 100*R^3
  let I := Set.Icc (startTime B R) (120*R^3)
  (∀ t ∈ I, let S := S_hold W μ
            |S t| ≤ R^(-1/2+ε) ∧
            |U.ret t - average W μ (fun l b =>
              M l - (∫ v in (0:ℝ)..age l t, jN b.A v)/M l)| ≤ R^(-q) ∧
            (t ≤ R^(5/4:ℝ) → |S t|+|U.ret t - expect μ M| ≤ R^(-q)) ∧
            (R^(7/4:ℝ) ≤ t →
              |P_rel W μ t - average W μ (fun l b => accepted (B.designs.design l.1)
                (ρ b.h (age l t))/(M l)^2)| ≤ R^(-4+ε))) ∧
  (∀ n (t : Fin (n+1) → ℝ), Monotone t → Set.range t ⊆ I →
    (∑ j : Fin n, |S_hold W μ (t j.succ)-S_hold W μ (t j.castSucc)|) ≤ R^(-1/2+ε)) ∧
  ∀ w₁ ∈ I, ∀ w₂ ∈ Set.Icc w₁ (lastTime-16*R^(3/2:ℝ)),
    |S_terminal W μ lastTime w₁ w₂| ≤ R^(-q)

def BareReadings (i : Bool) :=
  (∀ R > 0, conserved (B.pair.ref i) w R 8) ∧
  ∃ R₀ > (0:ℝ), ∃ (U : ∀ R > R₀, GeometryRead B i R)
    (A : ∀ R > R₀, Cover R) (D : ∀ R > R₀, NullDates B.Y B.travel i R),
    (∀ ε > (0:ℝ), ∀ q > (0:ℝ), ∀ gap > (0:ℝ), ∀ᶠ R in atTop, ∀ h,
      massTests (U R h) B.pair F i ε ∧ transit B i R ε q (U R h) ∧
      endpointTests B.H (A R h) B.prices i ε gap (D R h) (U R h)) ∧
    ∀ u > (0:ℝ), ∀ v ∈ Set.Ioo u 100, ∀ ε > (0:ℝ), ∀ᶠ R in atTop,
      ∀ h, fractional B.H (A R h) B.pair F w i u v ε

end BH

end QG.ScalarModel
