import QG.ScalarModel.BlackHoles.ReservedPairs

/-! Counting tests for Theorem 14. Upper bounds and simultaneous attainment for basis,
hidden and readable states, with a pressure bound for emitting trials. -/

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

namespace Body

inductive Count where
  | basis | hidden | readable
  deriving DecidableEq

variable {b : Radius} {d : ℕ}
variable (B : BH.System w f J F) (b : Radius) (t : Trial)

def basisTest (R : ℝ) (v : x.H.E) (V : Iso (Dits d) x.H) (δ : ℝ) :=
  (∑ j : Fin d, halfDist (outside x (sphere B b t R)) (V (ket j)) v) ≤ d*δ

def b₁ (R ε : ℝ) (V : Iso (Dits d) x.H) :=
  (∑ j : Fin d, success B t R ε (V (ket j)))/d

def target (R : ℝ) (q : Count) (test : Bool) :=
  let s := sizeCost B t R
  exponent (totalMass B t R) + if q = .basis ∧ ¬test then s else -s

def passes (R : ℝ) (v : x.H.E) (V : Iso (Dits d) x.H) (q : Count)
    (test : Bool) (ε δ : ℝ) :=
  0 < d ∧ (∀ ψ, ‖ψ‖ = 1 → accepted B t R δ (V ψ)) ∧ basisTest B b t R v V δ ∧
    (test → 1-δ ≤ b₁ B t R ε V) ∧
    match q with
    | .basis => True
    | .hidden => specifiedPrivacy (isometry V) (outside x (sphere B b t R)) v δ
    | .readable => RecoverOn (isometry V) (inside x (sphere B b t R)) δ

def countBounds (v : ℝ → x.H.E) :=
  ∀ q test, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ξ > (0:ℝ),
    ∃ δ > (0:ℝ), ∀ᶠ R in atTop, ∀ (d : ℕ) (V : Iso (Dits d) x.H),
      passes B b t R (v R) V q test ε δ → Real.log d ≤ target B t R q test + ξ*R^2

def pressureBound (v : ℝ → x.H.E) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ξ > (0:ℝ), ∀ η > (0:ℝ),
    ∃ δ > (0:ℝ), ∀ᶠ R in atTop, ∀ (d : ℕ) (V : Iso (Dits d) x.H),
      passes B b t R (v R) V .basis false ε δ →
      target B t R .hidden true + ξ*R^2 ≤ Real.log d → b₁ B t R ε V ≤ 1/4 + η

def references (v : ℝ → x.H.E) :=
  ∃ C > (0:ℝ), ∀ᶠ R in atTop, exterior B b t R C (v R)

def attains (e : Background x) (S : History → Tangent) (v : ℝ → x.H.E) :=
  ∀ q test, ∃ (d : ℝ → ℕ) (V : ∀ R, Iso (Dits (d R)) x.H) (C : ℝ) (δ η : ℝ → ℝ),
    0 < C ∧ rapid atTop id δ ∧ Tendsto η atTop (𝓝 0) ∧
    (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ R in atTop,
      passes B b t R (v R) (V R) q test ε (η R)) ∧
    ∀ᶠ R in atTop,
      |Real.log (d R) - target B t R q test| ≤ η R*R^2 ∧
      (t.emitting → q = .hidden →
        let r := sphere B b t R
        jointRegister w e S (V R) R r (sizeCost B t R) (η R*R^2) (δ R) ∧
          RecoverOn (isometry (V R)) (inside x r) (δ R) ∧ exchange (V R) (inside x r) (δ R) C)

def tests (e : Background x) (S : History → Tangent) :=
  (∃ v, references B b t v) ∧ ∀ v, references B b t v →
    countBounds B b t v ∧ attains B b t e S v ∧ (t.emitting → pressureBound B b t v)

theorem basisPlus (R : ℝ) (i l : Bool) :
    target B (.bare i l) R .basis false =
      exponent (means B i R (mark l*R^3)) + R^2*oldEntropy B.pair F i (mark l) := by
  simp [target, totalMass, sizeCost]

theorem basisMinus (R : ℝ) (i l : Bool) :
    target B (.bare i l) R .basis true = target B (.bare i l) R .hidden false := by
  simp [target]

end Body
end BH

end QG.ScalarModel
