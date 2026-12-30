import QG.Scalar.Dynamics.Einstein.Response.ResponseShareWaits
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseRestriction
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadInactiveWait

/-! Select the reached response wait on a strict subsequence. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private ordinary_free_zero from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private response_zero_coefficient from QG.Scalar.Dynamics.Einstein.Response.ResponseShareWaits

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Zero and low-clock waits keep the original indices. The active case
selects a subsequence satisfying both clock bounds and permits a further
strict extraction for the wait. -/
theorem response_wait_select {c : Constants} {X : Realized c} {N j₀ : ℕ} {W : Windows}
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
      ∀ T : ℝ, T ≠ 0 →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ResponseShareWait C w W δ a f S (L ∘ φ ∘ ψ)
          (b ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) u T) :
    ∀ {φ x u v}, StrictMono φ → P φ x →
      ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) x u v → ∀ T : ℝ,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ResponseShareWait C w W δ a f S (L ∘ φ ∘ ψ)
        (b ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) u T := by
  intro φ x u v hφ hP hx T
  have hsφ : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop, hs.2.comp hφ.tendsto_atTop⟩
  by_cases hZero : T = 0
  · subst T
    refine ⟨id, strictMono_id, x, 0, hP, hx.entry, ?_, broad_input_zero _, ?_,
      response_zero_coefficient ?_⟩
    · refine (BroadTransfer.refl (x := X) S hsφ.1 (broadFrameLabel c (L ∘ φ) x)).congr
        EventuallyEq.rfl EventuallyEq.rfl (.of_forall fun n p => ?_)
      change p = pulseRadialWait f (L (φ n) * 0) p
      rw [mul_zero, pulseRadialWait_apply, ordinary_free_zero (x := X),
        LinearIsometryEquiv.symm_apply_apply]
    · convert BroadSmall.zero (b ∘ φ ∘ id) using 1
      funext n
      simp only [Function.comp_apply, id_eq, freeFlight_zero, Pi.zero_apply, smul_zero, sub_self]
    · exact .of_forall fun n => by
        simpa only [broadShareComplement, freeFlight_zero, sub_self, smul_zero] using
          (EventuallyEq.rfl : (0 : Amp) =ᵐ[volume] 0)
  rcases broad_active_extract hW hsφ hx.entry with hClock | ⟨χ, hχ, hClock⟩
  · obtain ⟨hy, hMotion⟩ := hLow hφ hP hx.entry hClock T
    refine ⟨id, strictMono_id, _, 0, hy, hx.entry.flight T, hMotion, broad_input_zero _, ?_,
      response_zero_coefficient (hx.low_complement C w hw hδ ha hsφ hClock T)⟩
    convert BroadSmall.zero (b ∘ φ ∘ id) using 1
    funext n
    simp only [Function.comp_apply, id_eq, Pi.zero_apply, smul_zero, sub_self]
  · obtain ⟨ψ, hψ, hWait⟩ :=
      hHigh (hφ.comp hχ) (hSub hφ hP hχ) (hx.subseq hχ.tendsto_atTop) hClock T hZero
    exact ⟨χ ∘ ψ, hχ.comp hψ, hWait⟩

end QG.Scalar.Fields
