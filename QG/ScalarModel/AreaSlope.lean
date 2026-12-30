import QG.ScalarModel.Optics

/-! Theorem 8. Frame-by-frame subtraction, derivative before dilation and thickness last.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c} {e : Background x}
namespace Null

variable {H : Harmonics} {I : Band} (w : Field x) (B : FlatInverse e H I)

def chosen (S : Set Species) (Y : Profile) : Prop := ∀ j, j.type ∉ S → Y j = 0

def intervalRead (L : ℝ) (Y : Profile) := unitaryOp (w.W (dilate L (B.test Y)))

def intervalAlgebra (S : Set Species) (L : ℝ) :=
  generated {A | ∃ Y, chosen S Y ∧ smoothList Y I.range ∧ A = intervalRead w B L Y}

def physicalFrames (S : Set Species) (L : ℝ)
    (F : Corners x.H (intervalAlgebra w B S L)) : Prop :=
  ∀ n, ∃ V : Submodule ℝ Profile, Module.Finite ℝ V ∧
    (∀ Y ∈ V, smoothList Y I.range ∧ chosen S Y ∧
      ((∀ Z ∈ V, (pairAmp (B.test Y) (B.test Z)).im = 0) → Y = 0)) ∧
    Set.range (F.view n).left.pull =
      generated {A | ∃ Y ∈ V, A = intervalRead w B L Y}

def areaRead (S : Set Species) (L : ℝ) (ρ : State x.H) (s k : ℝ) :=
  ∃ ω : State x.H, (∀ A, ω.read A = ev x.o A) ∧
  (∃ F, physicalFrames w B S L F) ∧
  ∀ F, physicalFrames w B S L F → ∃ D, FrameSubtraction F ρ ω s k D

def displaced (L : ℝ) (Y : Profile) (ρ : State x.H) :=
  ∀ A, ρ.read A = ev (intervalRead w B L Y x.o) A

def hiddenLetter (S : Set Species) (Y : Profile) (L : ℝ)
    (s : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ σ, displaced w B L Y σ ∧ areaRead w B S L σ 0 d ∧
  ∀ p ∈ Set.Icc (0:ℝ) 1, ∃ ρ : State x.H,
    (∀ A, ρ.read A = (1-p:ℝ) * ev x.o A + p * σ.read A) ∧
    areaRead w B S L ρ (s p) (p*d)

def RarePrior (S : Set Species) (Y : Profile) (Gm : ℝ) :=
  let a := 8*Real.pi*c.G*focus I Y
  let m := 2*Real.pi/c.hbar*modular I Y
  let q := (4*Gm*c.hbar)⁻¹ * (modular I Y/focus I Y)
  ContDiffAt ℝ 2 (loss e I (B.test Y) (B.bundle Y)) 0 ∧
  iteratedDeriv 2 (loss e I (B.test Y) (B.bundle Y)) 0 / 2 = a ∧
  ∃ (s : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (C : ℝ), 0 < C ∧
    (∀ᶠ L in atTop, hiddenLetter w B S Y L (s L) (d L) ∧
      HasDerivWithinAt (s L) (d L) (Set.Ici 0) 0 ∧
      |B.areaLoss Y L - a| ≤ C/L ∧
      ∀ σ, displaced w B L Y σ → MeanBound σ x.D.energy (C/L)) ∧
    Tendsto (fun L => d L / B.areaLoss Y L) atTop (𝓝 q) ∧
    ∀ a₀ > (0:ℝ),
      (∀ j : ℕ, ∃ D > (0:ℝ), ∀ᶠ L in atTop, ∀ p ∈ Set.Ioc 0 (L^(-a₀)),
        |s L p / p - m| ≤ D * (1+Real.log L)^(-(j:ℤ))) ∧
      ∀ ε > (0:ℝ), ∀ᶠ L in atTop, ∀ p ∈ Set.Ioc 0 (L^(-a₀)),
        |s L p / (p*B.areaLoss Y L) - q| < ε

def layer (I : Band) (h M : ℝ) (Y : Profile) :=
  smoothList Y I.range ∧ smoothList Y (Set.Ioo (I.B-h) I.B) ∧ modular I Y = M

def MenuBound (Gm : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n (Y : Fin n → Profile) S,
    (∀ j, chosen S (Y j) ∧ smoothList (Y j) I.range ∧
      smoothList (Y j) (Set.Ioo (I.B-h) I.B)) →
    ∀ᶠ L in atTop, ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) ≤ 1 →
      let D := ∑ i, p i * B.areaLoss (Y i) L
      0 < D → ∃ ρ : State x.H, ∃ s k,
        (∀ A, ρ.read A = (1 - ∑ i, p i : ℝ) * ev x.o A +
          ∑ i, p i * ev (intervalRead w B L (Y i) x.o) A) ∧
        areaRead w B S L ρ s k ∧ s ≤ ((4*Gm*c.hbar)⁻¹+ε)*D

def SharpSlope (Gm : ℝ) :=
  MenuBound w B Gm ∧ ∀ M > (0:ℝ),
    (∀ᶠ h in 𝓝[>] (0:ℝ), ∃ Y, layer I h M Y) ∧
    ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ Y, layer I h M Y →
      ∀ S, chosen S Y → ∀ a > (0:ℝ), ∀ᶠ L in atTop,
        ∃ s d, hiddenLetter w B S Y L s d ∧
          ∀ p ∈ Set.Ioc 0 (L^(-a)), |s p / p - 2*Real.pi*M/c.hbar| < ε ∧
            |B.areaLoss Y L - 8*Real.pi*Gm*M| < ε ∧
            |s p / (p*B.areaLoss Y L) - (4*Gm*c.hbar)⁻¹| < ε

end Null

open Null in
def AreaSlope (w : Field x) (e : Background x) (Gm : ℝ) :=
  MeasuredG w Gm ∧ ∃ H : Harmonics, ∀ I, ∃ B : FlatInverse e H I,
    SharpSlope w B Gm ∧ ∀ Y, smoothList Y I.range → Y ≠ 0 → 0 < focus I Y ∧
      ∀ S, chosen S Y → RarePrior w B S Y Gm

end QG.ScalarModel
