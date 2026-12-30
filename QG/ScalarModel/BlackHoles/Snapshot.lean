import QG.ScalarModel.BlackHoles.SortedArea

/-! Volume V · Finite body comparison, the sharper time-local cost, and the readings at an
approximate entropy maximum. -/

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

def taylorBody (s : Live B) (m : ℕ) (X : Space3) (R : ℝ)
    (v : x.H.E) (N : Link D L) :=
  ‖X‖ ≤ R^(1/4:ℝ) ∧ ∃ j, ∀ n, ∀ᵐ k ∂volume,
    let z := -Complex.I*⟪X,Body.momentum c k⟫_ℝ
    x.F.wave n v k =
      (∑ i ∈ Finset.range (⌈R^4⌉₊+1), z^i/i.factorial) •
        x.F.wave n ((N.source s).bodies.axis m j) k

variable (Z : Sorted N A i h)
def fillingRead (t ε q C : ℝ) (Φ : Pull Letters x.H) :=
  let y := t/R^3
  let M := R*z B.pair F i y
  let W := fun (s : Live B) (m : ℕ) => {v | ∃ X, taylorBody s m X R v N}
  let A₀ := ⋃ s ∈ Z.settings, ⋃ m : ℕ, ⋃ (_ : |mass s.val m-M| ≤ R*ε), W s m
  ∃ (n : ℕ) (V : Iso (Dits n) x.H) (F : Channel x.H x.H) (cut : Amp → Amp),
    Real.log n ≤ C*R^2 ∧ Set.range V = (Submodule.span ℂ A₀ : Set x.H.E) ∧
    (∀ f, Amplitude f →
      cut f =ᵐ[volume] (fun k => if frequency c k ∈ Body.hardBand M ∪
        Body.filling M ∪ Set.Icc (R^(2/5:ℝ)/C) (C*R^(2/5:ℝ)) ∨
        frequency c k ∈ Set.Icc (M^(-2/3:ℝ)) (M^(-2/5:ℝ)) then f k else 0) ∧
      F.pull (unitaryOp (x.F.D f)) = Real.exp (-(normAmp (f-cut f))^2/2) •
        unitaryOp (x.F.D (cut f))) ∧
    let J := isometry (actualAt A i h t) ∘ pullOp x.J.symm ∘ F.pull
    IsChannel Φ ∧ (∀ U, Φ U = J (projector V * U * projector V +
      ev x.o U • (1-projector V))) ∧ ErrorLE Φ J (R^(-q))

variable {C C' : ℝ} {τ : Option ℝ} (X : Eye T R C C' τ)
def costNow (ε q d : ℝ) :=
  ∀ y ∈ interior B.pair F i d,
    let t := R^3*y
    ∃ Φ, fillingRead Z t ε q C' Φ ∧
      ∀ ρ, ∃ u s v, received (onSurface X A i h t) ρ u ∧
        received (Z.Y.record.pull ∘ Z.Y.d.past y) ρ s ∧ received Φ ρ v ∧
        |u-s| + |v-s| ≤ R^(lagCost τ+ε)

def nearNow (S : Scores Z) (ε ξ : ℝ) :=
  ∀ ρ : State Letters, ∀ t ∈ Set.Icc (startTime B R) (C*R^3), ∀ s,
    received (onSurface X A i h t) ρ s →
    (∀ u ∈ Set.Icc (startTime B R) (C*R^3), ∃ r,
      received (onSurface X A i h u) ρ r ∧ r ≤ s+ξ*R) →
      |S.prob (t/R^3)-fraction F| ≤ ε

def pictures (ε q d ξ : ℝ) :=
  now X A i h ε q ∧ costNow Z X ε q d ∧
    (τ = none → ∃ S : Scores Z, nearNow Z X S ε ξ)

end IdleLaw

end BH
end QG.ScalarModel
