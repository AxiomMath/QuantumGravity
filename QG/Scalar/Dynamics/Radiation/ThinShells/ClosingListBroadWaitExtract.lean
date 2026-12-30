import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadGapWait

/-! Select the reached wait on its own strict subsequence. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

/-- The wait required by the list extraction uses the full reached
sequence at zero or low clock, and a further subsequence in the active case. -/
theorem broad_wait_extract {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {W : Windows} {δ a : ℝ} {X : Realized c}
    {f : Factors X} {S : Sectors X.H} {L b : ℕ → ℝ} {B : Shear c}
    {P : (ℕ → ℕ) → (ℕ → Amp) → Prop} {e : Canonical.Background (base c)}
    (hW : TrialOnsets W) (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b)
    (hc : PulseCoefficientLimit e w completedSectors (newtonCubicContact C w) B)
    (hSub : ∀ {φ p ψ}, StrictMono φ → P φ p → StrictMono ψ → P (φ ∘ ψ) (p ∘ ψ))
    (hLow : ∀ {φ x}, StrictMono φ → P φ x → BroadEntry c (L ∘ φ) (b ∘ φ) x →
      BroadLowClock c W (L ∘ φ) x → ∀ T : ℝ,
        P φ (fun n => freeFlight T (x n)) ∧
        BroadMotion X S (L ∘ φ) (broadFrameLabel c (L ∘ φ) x)
          (broadFrameLabel c (L ∘ φ) (fun n => freeFlight T (x n)))
          (fun n => pulseRadialWait f (L (φ n)*T)))
    (hHigh : ∀ {φ x u v}, StrictMono φ → P φ x →
      BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) x u v →
      (∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
        (broadShareStage W (L (φ n)))^(-6:ℝ) < E ∧
          (L (φ n))^(99/100:ℝ) ≤ L (φ n) * E) →
      ∀ T : ℝ, T ≠ 0 → BroadActiveWait e B W δ a f S (L ∘ φ) (b ∘ φ) (P φ) x u T) :
    ∀ {φ x u v}, StrictMono φ → P φ x →
      BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) x u v → ∀ T : ℝ,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadShareWait C w W δ a f S (L ∘ φ ∘ ψ)
        (b ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) u T := by
  exact broad_wait_subextract hW hδ ha hs hc hSub hLow fun hφ hP hx hClock T hT =>
    ⟨id,strictMono_id,hHigh hφ hP hx hClock T hT⟩

end QG.Scalar.Dynamics.Radiation
