import QG.ScalarModel.BlackHoles.Run

/-! Designs for Theorem 15. One product draw has to work for both pulses. Exhaust the mesh
after taking the large-radius limit at fixed design. -/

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

abbrev JointPlans (M : Body.Assignment f p) (A : Occupation B) (h : R ≥ A.first)
    (d : Mesh) (ε C δ : ℝ) :=
  ∀ i, Plan M A i h d ε C δ

variable (Q : JointPlans M A h d ε C δ)
abbrev Settings := ∀ i, (Q i).Settings

def probabilityOf {Ω : Type} [Fintype Ω] (good : Ω → Prop) :=
  ((Finset.univ.filter good).card:ℝ)/Fintype.card Ω

def oneRequest (ε : ℝ) :=
  0 < Fintype.card (Settings Q) ∧
  (∑ i, (wordCost (Q i).timing:ℝ)) ≤ R^(4+ε) ∧
  (∀ i, ∀ z : (Q i).Settings, Nonempty (Run (Q i) z))

def operated (ε ξ γ : ℝ) :=
  oneRequest Q ε ∧
    ∃ realization : ∀ i, ∀ z : (Q i).Settings, Run (Q i) z,
      1-ε ≤ probabilityOf (fun z : Settings Q => ∀ i, (realization i (z i)).success ε ξ γ)

def release (M : Body.Assignment f p) (A : Occupation B) :=
  ∃ s : ℕ → Mesh, refines s ∧
    ∀ ε ∈ Set.Ioo (0:ℝ) 1, ∀ γ > (0:ℝ), ∃ ξ > (0:ℝ),
      ∀ᶠ n in atTop, ∃ C > (1:ℝ),
        ∀ᶠ R in atTop, ∃ h : R ≥ A.first,
          ∃ Q : JointPlans M A h (s n) ε C (R^(-(n:ℝ))), operated Q ε ξ γ

theorem oneDraw (r : ∀ i, ∀ z : (Q i).Settings, Run (Q i) z)
    {z : Settings Q} {ξ γ : ℝ}
    (good : ∀ i, (r i (z i)).success ε ξ γ) :
    (r false (z false)).success ε ξ γ ∧ (r true (z true)).success ε ξ γ :=
  ⟨good false,good true⟩

end Driven
end BH

end QG.ScalarModel
