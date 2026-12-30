import QG.ScalarModel.BlackHoles.Harvest

/-! Volume V · Early collection before any reset, and the different experiment with an
inside precursor. -/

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

variable {T a₁ a₂ : ℝ} {s : Span F} {l : Catch s R T a₁ a₂}
variable (B : BH.System w f J F) {H : Harmonics} (W : Swap x H l)

def pressureEffect (i late : Bool) (R ε : ℝ) (P : Op x.H) :=
  0 ≤ P ∧ P ≤ 1 ∧ ∀ v, (ev v P).re = success B (.bare i late) R ε v

def totalMean (P : Apparatus x) (v : P.H.E) (q : ℝ) :=
  ∃ ρ τ, VectorInput P.split.left.pull v ρ ∧ VectorInput P.split.right.pull v τ ∧
    ρ.mean x.D.energy + τ.mean P.A = ENNReal.ofReal (c.mass*q) ∧ 0 ≤ q

def shortPulse (r C δ : ℝ) (before : Bool) (u : x.H.E) (v : W.kit.H.E) :=
  let P := W.kit
  let t := if before then 2*c.length/R else c.length/R
  ∃ (A : ℝ → Op P.H) (U : ℝ → Unitary P.H P.H),
    ContDiff ℝ 1 A ∧ tsupport A ⊆ Set.Ioo 0 t ∧ Evolved P A 0 t U ∧
    (∀ z ∈ Set.Icc 0 t, 0 ≤ A z ∧ ‖A z‖ ≤ C*R*c.mass ∧
      (if before ∧ z ≤ c.length/R then A z ∈ P.lab (inside x r)
       else A z ∈ P.lab (outside x (3*R)))) ∧
    (∃ k : ℂ, ‖k‖ = 1 ∧ ‖U t (W.start u)-k • v‖ ≤ δ) ∧
    (∃ p q, totalMean P (W.start u) p ∧ totalMean P (U t (W.start u)) q ∧ |q-p| ≤ δ*R) ∧
    let g := fun z => (ev (U z (W.start u)) (deriv A z)).re
    IntervalIntegrable g volume 0 t ∧ (∫ z in (0:ℝ)..t, |g z|) ≤ C*R*c.mass

def early (r C δ : ℝ) (physical powered : Bool) (u : x.H.E) :=
  let v := W.finish physical u
  ∃ V : Unitary x.H x.H, unitaryOp V ∈ inside x r ∧
    |measuredEnergy x (V u)-measuredEnergy x u| ≤ C*R^(-4/5:ℝ) ∧
    let y := W.finish physical (V u)
    (∃ ρ, VectorInput W.kit.split.left.pull y ρ ∧ MeanBound ρ x.D.energy (c.mass*C*R) ∧
      c.mass*R/C ≤ stateMean ρ x.D.energy) ∧
    ‖W.kit.split.left.pull (unitaryOp V.symm) y - v‖ ≤ δ ∧
    (powered → shortPulse W r C δ true u y)

variable {b : Radius} (p : Calibration b)
def prices (i late : Bool) (ε C δ : ℝ) (physical powered : Bool) :=
  let t := mark late*R^3
  let u := actual B.pair w i R t
  let y := W.finish physical u
  let r := within B b i R t
  let atT := muLaw B.pair F i (mark late)
  let Δ := muLaw B.pair F i a₁ - muLaw B.pair F i a₂
  let J := R^(5/3:ℝ)
  (∃ A, pressureEffect B i late R ε A ∧ (ev y (W.kit.split.left.pull A)).re ≤ δ) ∧
    early W r C δ physical powered u ∧
    if physical ∧ hasTensor s then
      (∃ ρ, VectorInput W.kit.split.left.pull y ρ ∧ MeanBound ρ x.D.energy (c.mass*C*R) ∧
        c.mass*R/C ≤ stateMean ρ x.D.energy) ∧
      (powered → W.balance y (R*(1-Δ)) (R*Δ) (δ*R) ∧ shortPulse W r C δ false u y)
    else
      vectorRms W.kit.split.left.pull x.D.energy y
        (c.mass*J*kappa p true ^ (-8/3:ℝ)*atT^(5/3:ℝ)) (c.mass*J*δ)

def collections (i late : Bool) (a₁ a₂ : ℝ) (s : ℝ → Span F) (powered : Bool) :=
  ∃ (C : ℝ) (δ : ℝ → ℝ), 1 ≤ C ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ R in atTop,
    ∃ (l : Catch (s R) R (mark late) a₁ a₂) (W : Swap x B.H l),
      ∀ ph, prices B W p i late ε C (δ R) ph powered

def Receipt :=
  ∀ i late, ∀ a₁ a₂, 0 < a₁ → a₁ < a₂ → a₂ < mark late →
    (∃ s : Span F, ¬hasTensor s) ∧
    (∀ s, collections B p i late a₁ a₂ (fun _ => s) false) ∧
    ∃ s, exhausts s ∧ (∀ᶠ R in atTop, hasTensor (s R)) ∧ collections B p i late a₁ a₂ s true

theorem pressureMixture {i late : Bool} {ε : ℝ} {P : Op x.H}
    (h : pressureEffect B i late R ε P) {d : ℕ} (V : Iso (Dits d) x.H) :
    b₁ B (.bare i late) R ε V = (∑ j : Fin d, (ev (V (ket j)) P).re)/d := by
  simp only [b₁, h.2.2]

end Body
end BH
end QG.ScalarModel
