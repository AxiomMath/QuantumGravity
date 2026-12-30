import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePath
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareReturn
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadInactiveWait
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadHistorySubsequence
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareSubsequence
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadSquareTime

/-! Select the fitted observation together with the reached history. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

/-- The endpoint uses the free observation whenever the low-clock test
holds, and otherwise uses the active observation on a strict subsequence. -/
theorem broad_observation_extract {c : Constants} {X : Realized c}
    {e : Canonical.Background X} {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    {W : Windows} {δ a : ℝ} {f : Factors X} {S : Sectors X.H} {B : Shear c}
    {L b : ℕ → ℝ} {s : History} {r : Amp}
    (hW : TrialOnsets W) (hs : SmallSignal L b)
    (hSub : ∀ {φ p ψ}, StrictMono φ → P φ p → StrictMono ψ → P (φ ∘ ψ) (p ∘ ψ))
    (hLow : ∀ {φ x}, StrictMono φ → BroadEntry c (L ∘ φ) (b ∘ φ) x →
      BroadLowClock c W (L ∘ φ) x →
      let y := fun n => toEnergy c (x n)
      BroadTimeSteps f S (L ∘ φ) (b ∘ φ) y y (fun n => normAmp (y n)^2))
    (hHigh : ∀ {φ}, StrictMono φ →
      ¬ Tendsto (fun n => (b (φ n))^2 * Real.sqrt (1+(W.stage ((L (φ n))^5):ℝ))) atTop (𝓝 0) →
      BroadShareObservation e W δ a f S (L ∘ φ) (b ∘ φ)
        (fun p => P φ p ∧ ¬ BroadLowClock c W (L ∘ φ) p ∧
          ∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (p n))^2
            (broadShareStage W (L (φ n)))^(-6:ℝ) < E ∧
              (L (φ n))^(99/100:ℝ) ≤ L (φ n)*E))
    (hclose : closing c s) (hr : Canonical.ReturnWave e s r)
    {φ : ℕ → ℕ} {y v : ℕ → Amp} (hφ : StrictMono φ) (hyP : P φ y)
    (hy : BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) y 0 v)
    (hPath : BroadHistory f S B (L ∘ φ) (b ∘ φ) s 0 (broadFrameLabel c (L ∘ φ) y))
    (hFit : FittedReturn e s (b ∘ φ) (fun n => toEnergy c (y n))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadFittedPath e f S B s (L ∘ ψ) (b ∘ ψ) := by
  have hSignal {σ : ℕ → ℕ} (hσ : StrictMono σ) : SmallSignal (L ∘ σ) (b ∘ σ) :=
    ⟨hs.1.comp hσ.tendsto_atTop, hs.2.comp hσ.tendsto_atTop⟩
  have hFree {σ : ℕ → ℕ} {p : ℕ → Amp} (hσ : StrictMono σ)
      (hp : BroadEntry c (L ∘ σ) (b ∘ σ) p) (hClock : BroadLowClock c W (L ∘ σ) p)
      (hTravel : BroadHistory f S B (L ∘ σ) (b ∘ σ) s 0 (broadFrameLabel c (L ∘ σ) p))
      (hEnd : FittedReturn e s (b ∘ σ) (fun n => toEnergy c (p n))) :
      BroadFittedPath e f S B s (L ∘ σ) (b ∘ σ) :=
    broad_fitted_free hEnd hTravel (hLow hσ hp hClock)
  rcases broad_active_extract hW (hSignal hφ) hy.entry with hClock | ⟨χ, hχ, hActive⟩
  · exact ⟨φ, hφ, hFree hφ hy.entry hClock hPath hFit⟩
  · let ψ := φ ∘ χ
    let y' := y ∘ χ
    have hψ : StrictMono ψ := hφ.comp hχ
    have hTop := hχ.tendsto_atTop
    have hy' := hy.subseq hTop
    have hPath' : BroadHistory f S B (L ∘ ψ) (b ∘ ψ) s 0 (broadFrameLabel c (L ∘ ψ) y') :=
      hPath.subseq hχ ((hSignal hφ).1.eventually_ge_atTop 0)
    have hFit' : FittedReturn e s (b ∘ ψ) (fun n => toEnergy c (y' n)) := hFit.subseq hTop
    refine ⟨ψ, hψ, ?_⟩
    by_cases hClock' : BroadLowClock c W (L ∘ ψ) y'
    · exact hFree hψ hy'.entry hClock' hPath' hFit'
    have hObs := @hHigh ψ hψ fun hSmall => hClock' (hFit'.low_square (W := W) hr (hSignal hψ) hSmall)
    exact BroadShareObservation.path hObs hclose ⟨hSub hφ hyP hχ, hClock', hActive⟩ hy' hPath' hFit'

end QG.Scalar.Dynamics.Radiation
