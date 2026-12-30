import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadHighWaits
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLowComplement
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadActiveClock
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadClockFloor

/-! Zero and low-clock waits, and extraction at a nonvanishing clock. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open private ordinary_free_zero from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private broad_wait_zero_coefficient from QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadHighWaits

set_option autoImplicit false

/-- At zero time or on a low clock with free transport, the wait has
zero nonlinear coefficient. -/
theorem broad_inactive_wait {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {W : Windows} {δ a : ℝ} {X : Realized c}
    {f : Factors X} {S : Sectors X.H} {L b : ℕ → ℝ} {P : (ℕ → Amp) → Prop}
    {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp}
    (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a) (hP : P x)
    (hx : BroadShareExpansion c W δ a L b x u v) (T : ℝ)
    (h : T = 0 ∨
      (BroadLowClock c W L x ∧ P (fun n => freeFlight T (x n)) ∧
        BroadMotion X S L (broadFrameLabel c L x)
          (broadFrameLabel c L (fun n => freeFlight T (x n)))
          (fun n => pulseRadialWait f (L n*T)))) :
    BroadShareWait C w W δ a f S L b P x u T := by
  rcases h with rfl | ⟨hLow, hyP, hMotion⟩
  · refine ⟨x, 0, hP, hx.entry, ?_, broad_input_zero _, ?_, broad_wait_zero_coefficient (c := c) ?_⟩
    · let g := broadFrameLabel c L x
      have hId : BroadMotion X S L g g (fun _ => LinearIsometryEquiv.refl ℂ X.H.E) :=
        ⟨BroadTransfer.refl (x := X) S hs.1 g, BroadVacuumTransfer.refl (x := X) S hs.1 g⟩
      refine hId.congr (EventuallyEq.rfl : g =ᶠ[atTop] g) (.of_forall fun n p => ?_)
      change p = pulseRadialWait f (L n * 0) p
      rw [mul_zero, pulseRadialWait_apply, ordinary_free_zero (x := X),
        LinearIsometryEquiv.symm_apply_apply]
    · convert BroadSmall.zero b using 1
      funext n
      simp only [freeFlight_zero, Pi.zero_apply, smul_zero, sub_self]
    · exact .of_forall fun n => by
        simpa only [broadShareComplement, freeFlight_zero, sub_self, smul_zero] using
          (EventuallyEq.rfl : (0 : Amp) =ᵐ[volume] 0)
  · refine ⟨fun n => freeFlight T (x n), 0, hyP, hx.entry.flight T, hMotion, broad_input_zero _,
      ?_, broad_wait_zero_coefficient (c := c) (hx.low_complement C w hδ ha hs hLow T)⟩
    convert BroadSmall.zero b using 1
    funext n
    simp only [Pi.zero_apply, smul_zero, sub_self]

/-- If the clock fails the full-sequence low test, one strict subsequence
satisfies both active lower bounds. -/
theorem broad_active_extract {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hW : TrialOnsets W) (hs : SmallSignal L b) (hx : BroadEntry c L b x) :
    BroadLowClock c W L x ∨ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x (φ n)))^2
        (broadShareStage W (L (φ n)))^(-6:ℝ) < e ∧
          (L (φ n))^(99/100:ℝ) ≤ L (φ n) * e := by
  rcases broad_clock_extract hs hx W with hLow | ⟨φ, hφ, ε, hε, he⟩
  · exact Or.inl hLow
  · exact Or.inr ⟨φ, hφ, broad_clock_floor hW (L := L ∘ φ)
      (e := fun n => xNorm 0 (toEnergy c (x (φ n)))^2)
      (hs.1.comp hφ.tendsto_atTop) hε (Eventually.of_forall he)⟩

end QG.Scalar.Dynamics.Radiation
