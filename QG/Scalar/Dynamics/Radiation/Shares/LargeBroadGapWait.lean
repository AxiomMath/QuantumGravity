import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadInactiveWait
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadActiveWait
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareExtract

/-! Extract a reached wait with an additional subsequence in the active regime. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- An active wait supplier can extract again after receiving the active clock bounds. -/
theorem broad_wait_subextract {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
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
      ∀ T : ℝ, T ≠ 0 → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        BroadActiveWait e B W δ a f S (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ)
          (P (φ ∘ ψ)) (x ∘ ψ) u T) :
    ∀ {φ x u v}, StrictMono φ → P φ x →
      BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) x u v → ∀ T : ℝ,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadShareWait C w W δ a f S (L ∘ φ ∘ ψ)
        (b ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) u T := by
  intro φ x u v hφ hP hx T
  have hSignal {σ : ℕ → ℕ} (hσ : StrictMono σ) : SmallSignal (L ∘ σ) (b ∘ σ) :=
    ⟨hs.1.comp hσ.tendsto_atTop, hs.2.comp hσ.tendsto_atTop⟩
  by_cases hZero : T = 0
  · exact ⟨id, strictMono_id, broad_inactive_wait (hSignal hφ) hδ ha hP hx T (.inl hZero)⟩
  rcases broad_active_extract hW (hSignal hφ) hx.entry with hClock | ⟨ψ, hψ, hClock⟩
  · exact ⟨id, strictMono_id, broad_inactive_wait (hSignal hφ) hδ ha hP hx T
      (.inr ⟨hClock, hLow hφ hP hx.entry hClock T⟩)⟩
  · have hφψ := hφ.comp hψ
    have hx' := hx.subseq hψ.tendsto_atTop
    obtain ⟨χ, hχ, hWait⟩ := hHigh hφψ (hSub hφ hP hψ) hx' hClock T hZero
    exact ⟨ψ ∘ χ, hψ.comp hχ, broad_active_wait (hSignal (hφψ.comp hχ)) hδ ha hc
      (hx'.subseq hχ.tendsto_atTop) T hWait⟩

/-- The near and far gap tests select the corresponding supplier on a strict subsequence. -/
theorem broad_gap_wait {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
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
    (hNear : ∀ {φ x u v}, StrictMono φ → P φ x →
      BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) x u v →
      (∀ᶠ n in atTop, let y := toEnergy c (x n)
        let d := L (φ n)*xNorm 0 y^2
        L (φ n)^(99/100:ℝ)/4 ≤ d ∧ d-‖L (φ n) • flux y‖ ≤ L (φ n)^(95/100:ℝ)) →
      ∀ T : ℝ, T ≠ 0 → BroadActiveWait e B W δ a f S (L ∘ φ) (b ∘ φ) (P φ) x u T)
    (hFar : ∀ {φ x u v}, StrictMono φ → P φ x →
      BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) x u v →
      (∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
        (broadShareStage W (L (φ n)))^(-6:ℝ) < E ∧
          (L (φ n))^(99/100:ℝ) ≤ L (φ n) * E ∧
          L (φ n)^(95/100:ℝ) < L (φ n)*E - ‖L (φ n) • flux (toEnergy c (x n))‖) →
      ∀ T : ℝ, T ≠ 0 → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        BroadActiveWait e B W δ a f S (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ)
          (P (φ ∘ ψ)) (x ∘ ψ) u T) :
    ∀ {φ x u v}, StrictMono φ → P φ x →
      BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) x u v → ∀ T : ℝ,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadShareWait C w W δ a f S (L ∘ φ ∘ ψ)
        (b ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) u T := by
  refine broad_wait_subextract hW hδ ha hs hc hSub hLow ?_
  intro φ x u v hφ hxP hx hEnergy T hT
  let g (n : ℕ) := L (φ n)*xNorm 0 (toEnergy c (x n))^2 -
    ‖L (φ n) • flux (toEnergy c (x n))‖
  let cutoff (n : ℕ) := L (φ n)^(95/100:ℝ)
  by_cases hGap : ∀ᶠ n in atTop, g n ≤ cutoff n
  · refine ⟨id, strictMono_id, hNear hφ hxP hx ?_ T hT⟩
    have hLength : ∀ᶠ n in atTop, 0 ≤ L (φ n) :=
      (hs.1.comp hφ.tendsto_atTop).eventually_ge_atTop 0
    filter_upwards [hLength, hEnergy, hGap] with n hLn hE hGapN
    have hQuarter : L (φ n)^(99/100:ℝ)/4 ≤ L (φ n)^(99/100:ℝ) :=
      div_le_self (Real.rpow_nonneg hLn _) (by norm_num)
    exact ⟨hQuarter.trans hE.2, hGapN⟩
  · have hFreq : ∃ᶠ n in atTop, cutoff n < g n :=
      (not_eventually.mp hGap).mono fun _ hn => lt_of_not_ge hn
    obtain ⟨ψ, hψ, hψGap⟩ := extraction_of_frequently_atTop hFreq
    have hTop := hψ.tendsto_atTop
    obtain ⟨χ, hχ, hWait⟩ :=
      hFar (hφ.comp hψ) (hSub hφ hxP hψ) (hx.subseq hTop) (by
        filter_upwards [hTop.eventually hEnergy] with n hn
        exact ⟨hn.1, hn.2, hψGap n⟩) T hT
    exact ⟨ψ ∘ χ, hψ.comp hχ, hWait⟩

end QG.Scalar.Dynamics.Radiation
