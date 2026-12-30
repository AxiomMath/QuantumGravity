import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCompare
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetSequence
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetFrames
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphExit

/-! Physical graph transport along a freely closing power-small history. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields QG.Spectral
open private ordinary_free_add ordinary_free_zero from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {N : ℕ} {L b : ℕ → ℝ}

private theorem powerHistory_choose {α β : Type*} [Nonempty α] [Nonempty β]
    {P : ℕ → α → β → Prop} (h : ∀ᶠ n in atTop, ∃ a b, P n a b) :
    ∃ (a : ℕ → α) (b : ℕ → β), ∀ᶠ n in atTop, P n (a n) (b n) := by
  classical
  have hAll (n : ℕ) : ∃ a b, (∃ a b, P n a b) → P n a b := by
    by_cases hn : ∃ a b, P n a b
    · obtain ⟨a,b,hab⟩ := hn
      exact ⟨a,b,fun _ => hab⟩
    · exact ⟨Classical.choice inferInstance,Classical.choice inferInstance,fun hp => (hn hp).elim⟩
  choose a b hab using hAll
  exact ⟨a,b,h.mono hab⟩

private theorem powerPlaced_exit (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) {l : ℝ} (hl : 0 < l)
    (b : ℝ) (u : x.H.E) :
    pulsePlacedWord f A S B T (amplitude c.hbar z) l b u =
      f.particle.symm (exitRun w (closingPulse c T z hz) l b (f.particle u)) := by
  have h := pulsePlacedWord_exit w A S B hx ha T z hz hl b ((x.F.scaling l).symm (f.particle u))
  dsimp only at h
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply] at h
  simpa only [LinearIsometryEquiv.symm_apply_apply] using (congrArg f.particle.symm h).symm

set_option maxHeartbeats 2400000 in
/-- Compose the placed single-pulse comparisons on their actual frames.
The reference is one free group element at the total macroscopic duration. -/
theorem powerHistory_transfer (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f) (hL : Tendsto L atTop atTop)
    {win : SplittingWindows N c} {B₀ : ℕ → Op x.H} {G : ℝ → ℝ} (d : ℕ) (hd : 128 ≤ d)
    (hPulse : ∀ (T : ℝ) (z : Label), Annular (amplitude c.hbar z) → ∀ (q : ℕ), 2 ≤ q →
      ∀ (Y v : ℕ → Amp) (X : ℕ → ℕ → Amp) (θ : ℕ → ℕ → ℝ),
        (∀ᶠ n in atTop, PulsePowerRun win S B₀ A T (amplitude c.hbar z) (L n) (b n)
          (G (L n)) q d 11 (Y n) (v n) (X n) (θ n)) →
        PowerTransfer x S L b (fun n => powerLabel (L n) (X n) 0) (fun n => powerLabel (L n) (X n) 11)
          (fun n => pulsePlacedWord f A S B T (amplitude c.hbar z) (L n) (b n))
          (fun _ => translations x.F.charge c.hbar (-T,0)))
    (h : History) (hh : closing c h) (q : ℕ) (hq : 2 ≤ q) {Y v Z V : ℕ → Amp}
    (hPath : ∀ᶠ n in atTop, PowerHistory win S B₀ A (L n) (b n) (G (L n)) q d
      (Y n) (v n) h (Z n) (V n)) :
    PowerTransfer x S L b (fun n => dilate (L n)⁻¹ (Y n)) (fun n => dilate (L n)⁻¹ (Z n))
      (fun n => (f.particle.trans (exitRun w h (L n) (b n))).trans f.particle.symm)
      (fun _ => translations x.F.charge c.hbar (-(duration h),0)) := by
  match h with
  | [] =>
    constructor
    · intro m _ ξ hξ
      refine ⟨m,le_rfl,?_⟩
      filter_upwards [hL.eventually_ge_atTop 1,hPath] with n hn hPath
      rw [PowerHistory] at hPath
      intro R hR _ u D hNorm hu
      have hD : 0 ≤ D := (norm_nonneg u).trans hNorm
      have hGrow : 1 ≤ (L n)^ξ := Real.one_le_rpow hn hξ.le
      obtain ⟨z,hz,hzN⟩ := hu
      refine ⟨z,?_,hzN.trans ?_⟩
      · simpa only [LinearIsometryEquiv.trans_apply,closingList_exit_nil,
          LinearIsometryEquiv.symm_apply_apply,hPath.1] using hz
      · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD hGrow) (pow_nonneg (zero_le_one.trans hR) _)
    · refine ⟨fun _ => 0,fun ξ _ => ⟨1,le_rfl,?_⟩⟩
      filter_upwards [hL.eventually_ge_atTop 1,hPath] with n hn hPath
      rw [PowerHistory] at hPath
      intro R hR _ u D hNorm _
      have hFree : translations x.F.charge c.hbar (-(duration []),0) u = u := by
        rw [translations_time,show duration [] = 0 from rfl,ordinary_free_zero]
      simp only [LinearIsometryEquiv.trans_apply,closingList_exit_nil,
        LinearIsometryEquiv.symm_apply_apply,hPath.1,hFree,show cis 0 = 1 by simp [cis],one_smul,
        sub_self,norm_zero]
      positivity [zero_le_one.trans hn,zero_le_one.trans hR,(norm_nonneg u).trans hNorm]
  | [(z,T)] =>
    have hz := hh.1 (z,T) (by simp)
    obtain ⟨X,θ,hRun⟩ := powerHistory_choose (P := fun n X θ =>
      PulsePowerRun win S B₀ A T (amplitude c.hbar z) (L n) (b n) (G (L n)) q d 11
        (Y n) (v n) X θ ∧ Z n = X 11 ∧ V n = powerHistoryNext win S B₀ A T (amplitude c.hbar z) (L n) (v n))
      (hPath.mono fun _ hn => by simpa only [PowerHistory] using hn)
    have hStart : (fun n => powerLabel (L n) (X n) 0) =ᶠ[atTop] (fun n => dilate (L n)⁻¹ (Y n)) :=
      hRun.mono fun n hn => congrArg (dilate (L n)⁻¹) hn.1.start
    have hFinish : (fun n => powerLabel (L n) (X n) 11) =ᶠ[atTop] (fun n => dilate (L n)⁻¹ (Z n)) :=
      hRun.mono fun n hn => congrArg (dilate (L n)⁻¹) hn.2.1.symm
    apply PowerTransfer.congr (θ := fun _ => 0)
      (hPulse T z hz q hq Y v X θ (hRun.mono fun _ hn => hn.1)) hStart hFinish
    · filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with n hn
      intro u
      rw [powerPlaced_exit w A S B hx ha T z hz hn (b n) u,
        closingList_exit_idlePulse w hz (closing_singleton_amplitude_zero hh)]
      simp only [LinearIsometryEquiv.trans_apply,closingList_exit_singleton w hh]
      simp [cis]
    · exact Eventually.of_forall fun _ _ => by rw [show duration [(z,T)] = T by simp [duration]]
  | (z,T) :: (u,t) :: tail =>
    have hz := hh.1 (z,T) (by simp)
    let rest := closingRest c T z hz u t tail
    have hRest : closing c rest := closingRest_closing hz hh
    let next n := powerHistoryNext win S B₀ A T (amplitude c.hbar z) (L n) (v n)
    have hPeel : ∀ᶠ n in atTop, ∃ X θ,
        PulsePowerRun win S B₀ A T (amplitude c.hbar z) (L n) (b n) (G (L n)) q d 11
          (Y n) (v n) X θ ∧
        PowerHistory win S B₀ A (L n) (b n) (G (L n)) (q+d*11) d (X 11) (next n) rest (Z n) (V n) := by
      filter_upwards [hPath] with n hn
      rw [PowerHistory] at hn
      obtain ⟨_,h⟩ := hn
      exact h
    obtain ⟨X,θ,hRun⟩ := powerHistory_choose hPeel
    have hHead := hPulse T z hz q hq Y v X θ (hRun.mono fun _ hn => hn.1)
    have hTail := powerHistory_transfer w A S B hx ha hL d hd hPulse rest hRest (q+d*11) (by omega)
      (hRun.mono fun _ hn => hn.2)
    have hStart : (fun n => powerLabel (L n) (X n) 0) =ᶠ[atTop] (fun n => dilate (L n)⁻¹ (Y n)) :=
      hRun.mono fun n hn => congrArg (dilate (L n)⁻¹) hn.1.start
    apply PowerTransfer.congr (θ := fun n => closingListWeylAngle c T z hz u (L n) (b n))
      (hHead.trans hL hTail) hStart EventuallyEq.rfl
    · filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with n hn
      intro y
      simp only [LinearIsometryEquiv.trans_apply]
      rw [powerPlaced_exit w A S B hx ha T z hz hn (b n) y,LinearIsometryEquiv.apply_symm_apply,
        closingList_exit_peel w T z hz u t tail hn (b n),map_smul]
    · exact Eventually.of_forall fun _ y => by
        simp only [LinearIsometryEquiv.trans_apply,translations_time]
        rw [ordinary_free_add]
        rfl
termination_by h.length
decreasing_by simp [closingRest]

end QG.Scalar.Dynamics.Radiation
