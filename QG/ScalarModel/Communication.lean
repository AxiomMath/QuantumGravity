import QG.ScalarModel.BlackHoles.Microstates

/-! Volumes V and VI · Reliable sizes, information observations and the whole mean. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
namespace Comm
variable {H K L : Hilbert}
structure Ensemble (H : Hilbert) where
  n : ℕ
  p : Fin n → ℝ
  state : Fin n → State H
  average : State H
  law : mixture p state average

structure Measurement (H : Hilbert) (M : Algebra H) (n : ℕ) where
  effect : Fin n → Op H
  positive : ∀ i, 0 ≤ effect i
  complete : ∑ i, effect i = 1
  access : ∀ i, effect i ∈ M

variable {M : Algebra H} {n : ℕ}
def outcome (D : Measurement H M n) (ρ : State H) := fun i => probability ρ (D.effect i)
def shannon {ι : Type} [Fintype ι] (p : ι → ℝ) := ∑ i, entropyWeight (p i)
def gain (a : Ensemble H) (D : Measurement H M n) :=
  shannon (outcome D a.average) - ∑ i, a.p i * shannon (outcome D (a.state i))

def quantumInfo (J : Split H K L) (ρ : State L) (r : ℝ≥0∞) :=
  ∃ a b σ, Reduced J.left.pull ρ a ∧ Reduced J.right.pull ρ b ∧
    productState J a b σ ∧ relative ρ σ = r

def referenceTest (M : Algebra H) (ρ : State H) (r : ℝ≥0∞) :=
  ∃ (K L : Hilbert) (J : Split H K L) (σ : State L), Reduced J.left.pull σ ρ ∧
    ∃ (m : ℕ) (Y : Hilbert) (A : Split (Dits m) K Y)
      (D : Channel H (Dits m)) (Λ : Channel L Y) (τ : State Y),
      Accessible M D.pull ∧ ProductAction J A D.pull (identityOp K) Λ.pull ∧
      Reduced Λ.pull σ τ ∧ quantumInfo A τ r

def identify (Φ : Pull (Dits n) H) (M : Algebra H) (p : ℝ) :=
  ∃ D : Measurement H M n, p = (∑ j, probability (stateAt j) (Φ (D.effect j)))/n

def reliable (Φ : Pull (Dits n) H) (M : Algebra H) (qu : Bool) (ε : ℝ) :=
  IsChannel Φ ∧ if qu then RecoverOn Φ M ε else ∃ p ≥ 1-ε/2, identify Φ M p

variable {c : Constants} (x : Realized c)
def paid (M : Algebra x.H) (qu every : Bool) (m ε r : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ r = Real.log n ∧ ∃ Φ : Channel (Dits n) x.H,
    reliable Φ.pull M qu ε ∧
    ∀ ρ : State (Dits n), (every ∨ maximallyMixed ρ) →
      ∃ σ, Reduced Φ.pull ρ σ ∧ MeanBound σ x.D.energy (m*c.mass)

def information (M : Algebra x.H) (qu : Bool) (m : ℝ) (r : ℝ≥0∞) :=
  if qu then ∃ ρ, MeanBound ρ x.D.energy (m*c.mass) ∧ referenceTest M ρ r
  else ∃ (a : Ensemble x.H) (n : ℕ) (D : Measurement x.H M n),
    MeanBound a.average x.D.energy (m*c.mass) ∧ r = ENNReal.ofReal (gain a D)

def sizes (M : Algebra x.H) (ε C m : ℝ) :=
  ∀ qu : Bool,
    (∀ r, paid x M qu false m ε r → r ≤ C*m^2) ∧
    (∃ r ≥ m^2/C, paid x M qu false m ε r) ∧
    (∀ r, information x M qu m r → r ≤ ENNReal.ofReal (C*m^(65/32:ℝ))) ∧
    (∃ r, ENNReal.ofReal (m^(65/32:ℝ)/C) ≤ r ∧ information x M qu m r)

def coefficient (ratio ε : ℝ) :=
  4*Real.pi*(2*ratio)^(3/4:ℝ)*(1-ε/2)^(-5/4:ℝ)

def sharp (M : ℝ → Algebra x.H) :=
  ∀ ε ∈ Set.Ico (0:ℝ) 1, ∀ r > (0:ℝ), ∀ B : ℝ → ℝ,
    Tendsto (fun m => B m/m) atTop (𝓝 r) → ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ∀ qu,
      (∀ s, paid x (M (B m)) qu false m ε s → s ≤ (coefficient r ε+δ)*m^2) ∧
      (∃ s ≥ (coefficient r ε-δ)*m^2, paid x (M (B m)) qu (decide (ε=0)) m ε s)

theorem flatValue : coefficient (1/2) 0 = 4*Real.pi := by
  norm_num [coefficient]

end Comm
end QG.ScalarModel
