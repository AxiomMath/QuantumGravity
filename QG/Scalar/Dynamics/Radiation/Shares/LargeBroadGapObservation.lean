import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadObservationExtract

/-! Split the observation supplier by the gap on the reached history. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- Extract a fitted path using the near- or far-gap supplier on a subsequence
where the corresponding gap test holds eventually. -/
theorem broad_gap_observation {c : Constants} {X : Realized c}
    {e : Canonical.Background X} {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    {W : Windows} {δ a : ℝ} {f : Factors X} {S : Sectors X.H} {B : Shear c}
    {L b : ℕ → ℝ} {s : History} {r : Amp}
    (hW : TrialOnsets W) (hs : SmallSignal L b)
    (hSub : ∀ {φ p ψ}, StrictMono φ → P φ p → StrictMono ψ → P (φ ∘ ψ) (p ∘ ψ))
    (hLow : ∀ {φ x}, StrictMono φ → BroadEntry c (L ∘ φ) (b ∘ φ) x →
      BroadLowClock c W (L ∘ φ) x →
      let y := fun n => toEnergy c (x n)
      BroadTimeSteps f S (L ∘ φ) (b ∘ φ) y y (fun n => normAmp (y n)^2))
    (hNear : ∀ {φ}, StrictMono φ → BroadShareObservation e W δ a f S (L ∘ φ) (b ∘ φ)
      (fun p => ∀ᶠ n in atTop, let y := toEnergy c (p n)
        let d := L (φ n)*xNorm 0 y^2
        L (φ n)^(99/100:ℝ)/4 ≤ d ∧ d-‖L (φ n) • flux y‖ ≤ L (φ n)^(95/100:ℝ)))
    (hFar : ∀ {φ}, StrictMono φ →
      ¬ Tendsto (fun n => (b (φ n))^2 * Real.sqrt (1+(W.stage ((L (φ n))^5):ℝ))) atTop (𝓝 0) →
      BroadShareObservation e W δ a f S (L ∘ φ) (b ∘ φ)
        (fun p => P φ p ∧ ¬ BroadLowClock c W (L ∘ φ) p ∧
          ∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (p n))^2
            (broadShareStage W (L (φ n)))^(-6:ℝ) < E ∧
              (L (φ n))^(99/100:ℝ) ≤ L (φ n)*E ∧
              L (φ n)^(95/100:ℝ) < L (φ n)*E - ‖L (φ n) • flux (toEnergy c (p n))‖))
    (hclose : closing c s) (hr : Canonical.ReturnWave e s r)
    {φ : ℕ → ℕ} {y v : ℕ → Amp} (hφ : StrictMono φ) (hyP : P φ y)
    (hy : BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) y 0 v)
    (hPath : BroadHistory f S B (L ∘ φ) (b ∘ φ) s 0 (broadFrameLabel c (L ∘ φ) y))
    (hFit : FittedReturn e s (b ∘ φ) (fun n => toEnergy c (y n))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadFittedPath e f S B s (L ∘ ψ) (b ∘ ψ) := by
  let gap (near : Bool) (σ : ℕ → ℕ) (p : ℕ → Amp) (n : ℕ) : Prop :=
    let z := toEnergy c (p n)
    let g := L (σ n)*xNorm 0 z^2 - ‖L (σ n) • flux z‖
    let cutoff := L (σ n)^(95/100:ℝ)
    if near then g ≤ cutoff else cutoff < g
  let P' (near : Bool) (σ : ℕ → ℕ) (p : ℕ → Amp) :=
    P σ p ∧ ∀ᶠ n in atTop, gap near σ p n
  have hSub' (near : Bool) {σ p τ} (hσ : StrictMono σ) (hp : P' near σ p)
      (hτ : StrictMono τ) : P' near (σ ∘ τ) (p ∘ τ) :=
    ⟨hSub hσ hp.1 hτ, hτ.tendsto_atTop.eventually hp.2⟩
  have hObs (near : Bool) {σ} (hσ : StrictMono σ)
      (hActive : ¬ Tendsto (fun n => (b (σ n))^2 *
        Real.sqrt (1+(W.stage ((L (σ n))^5):ℝ))) atTop (𝓝 0)) :
      BroadShareObservation e W δ a f S (L ∘ σ) (b ∘ σ)
        (fun p => P' near σ p ∧ ¬ BroadLowClock c W (L ∘ σ) p ∧
          ∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (p n))^2
            (broadShareStage W (L (σ n)))^(-6:ℝ) < E ∧
              (L (σ n))^(99/100:ℝ) ≤ L (σ n)*E) := by
    intro t p q ht ⟨hp, hNotLow, hEnergy⟩ hExpand hEnd
    cases near
    · refine (hFar hσ hActive) ht ⟨hp.1, hNotLow, ?_⟩ hExpand hEnd
      filter_upwards [hEnergy, hp.2] with n hE hGap
      exact ⟨hE.1, hE.2, hGap⟩
    · refine (hNear hσ) ht ?_ hExpand hEnd
      have hLength : ∀ᶠ n in atTop, 0 ≤ L (σ n) :=
        (hs.1.comp hσ.tendsto_atTop).eventually_ge_atTop 0
      filter_upwards [hLength, hEnergy, hp.2] with n hLn hE hGap
      have hQuarter : L (σ n)^(99/100:ℝ)/4 ≤ L (σ n)^(99/100:ℝ) :=
        div_le_self (Real.rpow_nonneg hLn _) (by norm_num)
      exact ⟨hQuarter.trans hE.2, hGap⟩
  by_cases hGap : ∀ᶠ n in atTop, gap true φ y n
  · exact broad_observation_extract hW hs (hSub' true) hLow (hObs true) hclose hr
      hφ ⟨hyP, hGap⟩ hy hPath hFit
  · have hFreq : ∃ᶠ n in atTop, gap false φ y n :=
      (not_eventually.mp hGap).mono fun _ hn => lt_of_not_ge hn
    obtain ⟨χ, hχ, hχGap⟩ := extraction_of_frequently_atTop hFreq
    have hTop := hχ.tendsto_atTop
    have hLength := (hs.1.comp hφ.tendsto_atTop).eventually_ge_atTop 0
    have hPath' : BroadHistory f S B (L ∘ φ ∘ χ) (b ∘ φ ∘ χ) s 0
        (broadFrameLabel c (L ∘ φ ∘ χ) (y ∘ χ)) := hPath.subseq hχ hLength
    exact broad_observation_extract hW hs (hSub' false) hLow (hObs false) hclose hr
      (hφ.comp hχ) ⟨hSub hφ hyP hχ, Eventually.of_forall hχGap⟩ (hy.subseq hTop)
      hPath' (hFit.subseq hTop)

end QG.Scalar.Dynamics.Radiation
