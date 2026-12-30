import QG.Scalar.Dynamics.Einstein.Response.ResponseAdvance
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseLowComplement
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadHighWaits

/-! Use the actual energy at the entrance to each wait, even on
the upper branch for the history. Zero dates cost no comparison. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry (xNorm_nonneg)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private ordinary_free_zero from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private broad_wait_zero_coefficient from QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadHighWaits

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem response_zero_coefficient {c : Constants} {u : ℕ → Amp}
    (hu : ∀ᶠ n in atTop, u n =ᵐ[volume] 0) :
    Tendsto (fun n => xNorm 0 (toEnergy c ((0 : ℕ → Amp) n - u n))) atTop (𝓝 0) :=
  squeeze_zero (fun _ => xNorm_nonneg _ _) (fun _ => le_add_of_nonneg_left (Real.sqrt_nonneg _))
    ((broad_wait_zero_coefficient (c := c) hu) 0).2

theorem response_share_waits {c : Constants} {X : Realized c} {N j₀ : ℕ} {W : Windows}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a : ℝ}
    {f : Factors X} {S : Sectors X.H} {L b : ℕ → ℝ} {P : (ℕ → Amp) → Prop}
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b)
    (hSoft : ∀ {x}, P x → BroadEntry c L b x → BroadLowClock c W L x → ∀ T : ℝ,
      P (fun n => freeFlight T (x n)) ∧ BroadTransfer X S L
        (broadFrameLabel c L x) (broadFrameLabel c L (fun n => freeFlight T (x n)))
        (fun n => pulseRadialWait f (L n*T)))
    (hHigh : ∀ {x u v}, P x → ResponseShareJet c W δ a L b x u v → ¬ BroadLowClock c W L x →
      ∀ T : ℝ, T ≠ 0 → ResponseShareWait C w W δ a f S L b P x u T) :
    ∀ {x u v}, P x → ResponseShareJet c W δ a L b x u v → ∀ T,
      ResponseShareWait C w W δ a f S L b P x u T := by
  intro x u v hP h T
  by_cases hz : T = 0
  · subst T
    refine ⟨x,0,hP,h.entry,?_,broad_input_zero _,?_,response_zero_coefficient ?_⟩
    · refine (BroadTransfer.refl (x := X) S hs.1 (broadFrameLabel c L x)).congr
        EventuallyEq.rfl EventuallyEq.rfl (.of_forall fun n p => ?_)
      change p = pulseRadialWait f (L n * 0) p
      rw [mul_zero,pulseRadialWait_apply,ordinary_free_zero (x := X),
        LinearIsometryEquiv.symm_apply_apply]
    · convert BroadSmall.zero b using 1
      funext n
      simp only [freeFlight_zero,Pi.zero_apply,smul_zero,sub_self]
    · exact .of_forall fun n => by
        simpa only [broadShareComplement,freeFlight_zero,sub_self,smul_zero] using
          (EventuallyEq.rfl : (0 : Amp) =ᵐ[volume] 0)
  by_cases hLow : BroadLowClock c W L x
  · obtain ⟨hy,hM⟩ := hSoft hP h.entry hLow T
    refine ⟨_,0,hy,h.entry.flight T,hM,broad_input_zero _,?_,
      response_zero_coefficient (h.low_complement C w hw hδ ha hs hLow T)⟩
    convert BroadSmall.zero b using 1
    funext n
    simp only [Pi.zero_apply,smul_zero,sub_self]
  exact hHigh hP h hLow T hz

end QG.Scalar.Fields
