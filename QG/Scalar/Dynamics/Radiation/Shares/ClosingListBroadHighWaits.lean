import QG.Scalar.Dynamics.Radiation.Shares.BroadHighSteps
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareAnnular
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareLimit

/-! Combine the low and high radial wait estimates at the reached centre. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private ordinary_free_zero from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem broad_wait_zero_coefficient {c : Constants} {u : ℕ → Amp}
    (hu : ∀ᶠ n in atTop, u n =ᵐ[volume] 0) :
    BroadCoefficientError c (fun n => toEnergy c ((0 : ℕ → Amp) n - u n)) := by
  apply (BroadCoefficientError.zero c).congr
  filter_upwards [hu] with n hn
  filter_upwards [hn] with p hp
  simp [toEnergy, weightedAmp, hp]

theorem BroadHighWaits.all {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {e : Canonical.Background (base c)} {B : Shear c}
    {W : Windows} {δ a : ℝ} {X : Realized c} {f : Factors X} {S : Sectors X.H} {L b : ℕ → ℝ} {P : (ℕ → Amp) → Prop}
    (h : BroadHighWaits e B W δ a f S L b P) (hs : SmallSignal L b)
    (hc : PulseCoefficientLimit e w completedSectors (newtonCubicContact C w) B)
    (hLow : ∀ {x}, P x → BroadEntry c L b x → BroadLowClock c W L x → ∀ T : ℝ,
      P (fun n => freeFlight T (x n)) ∧ BroadMotion X S L
        (broadFrameLabel c L x) (broadFrameLabel c L (fun n => freeFlight T (x n)))
        (fun n => pulseRadialWait f (L n*T)))
    (hZero : ∀ {x u v}, BroadShareExpansion c W δ a L b x u v → BroadLowClock c W L x → ∀ T : ℝ,
      ∀ᶠ n in atTop, broadShareComplement C w (broadShare W δ a (L n) (b n)) (L n) T u =ᵐ[volume] 0) :
    BroadShareWaits C w W δ a f S L b P := by
  intro x u v hxP hx T
  by_cases hT : T = 0
  · subst T
    refine ⟨x, 0, hxP, hx.entry, ?_, broad_input_zero _, ?_, broad_wait_zero_coefficient (c := c) ?_⟩
    · let g := broadFrameLabel c L x
      have hId : BroadMotion X S L g g
          (fun _ => LinearIsometryEquiv.refl ℂ X.H.E) :=
        ⟨BroadTransfer.refl (x := X) S hs.1 g,
          BroadVacuumTransfer.refl (x := X) S hs.1 g⟩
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
  by_cases hl : BroadLowClock c W L x
  · obtain ⟨hyP, hyMotion⟩ := hLow hxP hx.entry hl T
    refine ⟨fun n => freeFlight T (x n), 0, hyP, hx.entry.flight T, hyMotion,
      broad_input_zero _, ?_, broad_wait_zero_coefficient (c := c) (hZero hx hl T)⟩
    convert BroadSmall.zero b using 1
    funext n
    simp only [Pi.zero_apply, smul_zero, sub_self]
  · obtain ⟨z, hz, p, he, hp, hPulse⟩ := broad_share_annular_limit hc hs.1 T hx.linear
    obtain ⟨y, q, hyP, hy, hMotion, hPrice, hSmall, hHigh⟩ := h hxP hx hl T hT z hz he p hp
    exact ⟨y, q, hyP, hy, hMotion, hPrice, hSmall,
      broad_share_limit hs.1 (fun n => broad_share_unit W δ a (L n) (b n)) hx.linear hPulse hHigh⟩

end QG.Scalar.Dynamics.Radiation
