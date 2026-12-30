import QG.ScalarModel.Transport

/-! Volumes I and V · Conditional outputs on standard Borel records and the adaptive
composition step, including a retained idle. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Transport

variable {H K L R P Q T : Hilbert} {S Y Z : Type}
  [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace S] [StandardBorelSpace Y] [StandardBorelSpace Z]

/-- A conditional state is tested through the unnormalized operator-valued
measure. Its arbitrary values on null records have no effect. -/
def disintegrates (I : Instrument H K S Y) (s : S) (ρ : State H)
    (μ : Measure Y) (post : Y → State K) : Prop :=
  Prints I s ρ μ ∧
  ∀ B, Measurable (fun y => (post y).read B) ∧
    Integrable (fun y => (post y).read B) μ ∧
    ∀ E, MeasurableSet E →
      (∫ y in E, (post y).read B ∂μ) = ρ.read ((I.event s E).pull B)

def nextReading (J : Instrument K L (S × Y) Z) (s : S) (post : Y → State K)
    (D : Set (Y × Z)) (B : Op L) (y : Y) :=
  (post y).read ((J.event (s,y) (Prod.mk y ⁻¹' D)).pull B)

/-- Use the whole earlier record as a setting. The joined instrument can
in turn be used as the first input to this rule. -/
def joins (I : Instrument H K S Y) (J : Instrument K L (S × Y) Z)
    (F : Instrument H L S (Y × Z)) :=
  (∀ s E, MeasurableSet E →
    (F.event s (Prod.fst ⁻¹' E)).pull 1 = (I.event s E).pull 1) ∧
  ∀ s ρ, ∃ (μ : Measure Y) (post : Y → State K), disintegrates I s ρ μ post ∧
    ∀ D, MeasurableSet D → ∀ B,
      Integrable (nextReading J s post D B) μ ∧
      ρ.read ((F.event s D).pull B) = ∫ y, nextReading J s post D B y ∂μ

def retains (A : Split H R P) (B : Split K R Q)
    (I : Instrument H K S Y) (V : Instrument P Q S Y) :=
  ∀ s E, MeasurableSet E → ∀ X U,
    (V.event s E).pull (B.left.pull X * B.right.pull U) =
      A.left.pull ((I.event s E).pull X) * A.right.pull U

def adaptive (H : Hilbert) :=
  ∀ (K L : Hilbert) (S Y Z : Type)
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace S] [StandardBorelSpace Y] [StandardBorelSpace Z]
    (I : Instrument H K S Y) (J : Instrument K L (S × Y) Z),
    ∃ F : Instrument H L S (Y × Z), joins I J F ∧
    (∀ s ρ, ∃ μ post, disintegrates F s ρ μ post) ∧
    ∀ (R P Q T : Hilbert) (A : Split H R P) (B : Split K R Q) (C : Split L R T),
      ∃ V W U, retains A B I V ∧ retains B C J W ∧ retains A C F U ∧ joins V W U

theorem firstRecord {I : Instrument H K S Y} {J : Instrument K L (S × Y) Z}
    {F : Instrument H L S (Y × Z)} (h : joins I J F)
    (ρ : State H) (s : S) (E : Set Y) (he : MeasurableSet E) :
    (F.event s (Prod.fst ⁻¹' E)).probability ρ = (I.event s E).probability ρ := by
  unfold Operation.probability
  rw [h.1 s E he]

theorem conditionalOn {I : Instrument H K S Y} {s : S} {ρ : State H}
    {μ : Measure Y} {post : Y → State K} (h : disintegrates I s ρ μ post)
    {E : Set Y} (he : MeasurableSet E) {σ : State K}
    (branch : (I.event s E).conditionalState ρ σ) (B : Op K) :
    (∫ y in E, (post y).read B ∂μ) = μ.real E • σ.read B := by
  rw [(h.2 B).2.2 E he, branch.2, h.1.2 E he]

end Transport

end QG.ScalarModel
