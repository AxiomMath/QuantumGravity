import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseWaitSelect

/-! Select the reached response wait on a strict subsequence. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Zero and low-clock waits keep the original indices. The active case
restricts to a subsequence satisfying both clock bounds. -/
theorem response_wait_extract {c : Constants} {X : Realized c} {N j₀ : ℕ} {W : Windows}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a : ℝ}
    {f : Factors X} {S : Sectors X.H} {L b : ℕ → ℝ} {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    (hW : TrialOnsets W) (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b)
    (hSub : ∀ {φ p ψ}, StrictMono φ → P φ p → StrictMono ψ → P (φ ∘ ψ) (p ∘ ψ))
    (hLow : ∀ {φ x}, StrictMono φ → P φ x → BroadEntry c (L ∘ φ) (b ∘ φ) x →
      BroadLowClock c W (L ∘ φ) x → ∀ T : ℝ,
        P φ (fun n => freeFlight T (x n)) ∧
        BroadTransfer X S (L ∘ φ) (broadFrameLabel c (L ∘ φ) x)
          (broadFrameLabel c (L ∘ φ) (fun n => freeFlight T (x n)))
          (fun n => pulseRadialWait f (L (φ n) * T)))
    (hHigh : ∀ {φ x u v}, StrictMono φ → P φ x →
      ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) x u v →
      (∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n)) ^ 2
        (broadShareStage W (L (φ n))) ^ (-6 : ℝ) < E ∧
          (L (φ n)) ^ (99 / 100 : ℝ) ≤ L (φ n) * E) →
      ∀ T : ℝ, T ≠ 0 → ResponseShareWait C w W δ a f S (L ∘ φ) (b ∘ φ) (P φ) x u T) :
    ∀ {φ x u v}, StrictMono φ → P φ x →
      ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) x u v → ∀ T : ℝ,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ResponseShareWait C w W δ a f S (L ∘ φ ∘ ψ)
        (b ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) u T := by
  exact response_wait_select hW hw hδ ha hs hSub hLow
    (fun hφ hP hx hE T hT => ⟨id,strictMono_id,hHigh hφ hP hx hE T hT⟩)

end QG.Scalar.Fields
