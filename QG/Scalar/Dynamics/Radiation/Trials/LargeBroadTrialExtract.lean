import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadInactiveWait
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialScaled
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareSubsequence

/-! The low and active clock cases cover the entire scaled trial eventually. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel
open Scattering (TrialOnsets)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false

/-- A predicate established on low-clock and active subsequences holds
eventually at every point of the unit ray. -/
theorem broad_trial_extract {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hW : TrialOnsets W) (hs : SmallSignal L b) (hx : BroadEntry c L b x) (P : ℕ → Amp → Prop)
    (lo : ∀ (φ : ℕ → ℕ) (y : ℕ → Amp), StrictMono φ → BroadEntry c (L ∘ φ) (b ∘ φ) y →
      BroadLowClock c W (L ∘ φ) y → ∀ᶠ n in atTop, P (φ n) (y n))
    (hi : ∀ (φ : ℕ → ℕ) (y : ℕ → Amp), StrictMono φ → BroadEntry c (L ∘ φ) (b ∘ φ) y →
      (∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (y n))^2
        (broadShareStage W (L (φ n)))^(-6 : ℝ) < e ∧ (L (φ n))^(99/100 : ℝ) ≤ L (φ n)*e) →
      ∀ᶠ n in atTop, P (φ n) (y n)) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, P n (t • x n) := by
  classical
  by_contra hEventually
  obtain ⟨φ, hφ, hFails⟩ := extraction_of_frequently_atTop (not_eventually.mp hEventually)
  have hChoice (n : ℕ) : ∃ t ∈ Icc (0 : ℝ) 1, ¬ P (φ n) (t • x (φ n)) := by
    obtain ⟨t, hFailsAt⟩ := not_forall.mp (hFails n)
    exact ⟨t, (not_imp.mp hFailsAt).1, (not_imp.mp hFailsAt).2⟩
  choose t ht hFailsAt using hChoice
  let y (n : ℕ) := t n • x (φ n)
  have hSignal : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop, hs.2.comp hφ.tendsto_atTop⟩
  have hy : BroadEntry c (L ∘ φ) (b ∘ φ) y :=
    (hx.subseq hφ.tendsto_atTop).unit_smul (Eventually.of_forall fun n =>
      (abs_of_nonneg (ht n).1).trans_le (ht n).2)
  rcases broad_active_extract hW hSignal hy with hLow | ⟨ψ, hψ, hActive⟩
  · obtain ⟨n, hn⟩ := (lo φ y hφ hy hLow).exists
    exact hFailsAt n hn
  · obtain ⟨n, hn⟩ := (hi (φ ∘ ψ) (y ∘ ψ) (hφ.comp hψ) (hy.subseq hψ.tendsto_atTop) hActive).exists
    exact hFailsAt (ψ n) hn

end QG.Scalar.Dynamics.Radiation
