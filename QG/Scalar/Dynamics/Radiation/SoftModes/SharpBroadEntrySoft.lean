import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadEntryFlight
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftMotion
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadSoftTime

/-! Broad entry data supply the smallness tests for the installed radial wait. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open Canonical.RadialDelay (Windows)
open private normAmp_smul_real from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem broad_entry_soft_profile (W : Windows) {L b : ℕ → ℝ} {u : ℕ → Amp}
    (hu : BroadEntry c L b u) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => xNorm 1 (toEnergy c (u n))^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    let y := fun n => toEnergy c (u n)
    BroadLabels c L y ∧ ∃ M : ℕ → ℝ, (∀ i, 0 ≤ M i) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, SmoothEnergy (y n) ∧ (∀ i, xNorm i (y n) ≤ M i) ∧
        Amplitude (toAmp c (y n)) ∧ xNorm 1 (y n)^2 * (1 + (W.stage ((L n)^5) : ℝ)) ≤ ε := by
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  have hy := (hu.labels hs.1 hb W).1
  obtain ⟨M, hM, hBound⟩ := hy.bounded
  refine ⟨hy, M, hM, ?_⟩
  intro ε hε
  filter_upwards [hy.smooth, hBound, hsmall.eventually_le_const hε]
    with n hSmooth hBound hStage
  exact ⟨hSmooth.1, hBound, hSmooth.2, hStage⟩

theorem broad_label_soft_motion (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    (hOrder : QG.Scalar.Integration.JointOrders x.F f.radial)
    {L b : ℕ → ℝ} {u : ℕ → Amp} (hu : BroadEntry c L b u) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => xNorm 1 (toEnergy c (u n))^2 * (1 + (R₀.d.windows.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (T : ℝ) :
    BroadMotion x S L (broadFrameLabel c L u) (broadFrameLabel c L (fun n => freeFlight T (u n)))
      (fun n => pulseRadialWait f (L n*T)) := by
  obtain ⟨ε, hε, hMotion⟩ :=
    softBroadMotion R₀ S hF hControl hLower hUpper hd₀ hRadial hRadialInv hOrders hOrder
  obtain ⟨hy, M, hM, hProfile⟩ := broad_entry_soft_profile R₀.d.windows hu hs hsmall
  refine hMotion M hM hs.1 T ?_ (.of_forall (broad_frame_flight c L u T)) hy.centre ?_
  · exact (hProfile ε hε).mono fun n ⟨hSmooth, hBound, hAmp, hStage⟩ =>
      ⟨toEnergy c (u n), hSmooth, hBound, hAmp, hStage, rfl⟩
  · filter_upwards [hs.1.eventually_ge_atTop 1, hy.size, hy.smooth] with n hL hSize hSmooth
    have hL₀ : 0 ≤ L n := zero_le_one.trans hL
    have hSize' : L n^(1/20000 : ℝ) ≤ L n := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/20000 : ℝ) ≤ 1)
    unfold broadFrameLabel
    rw [normAmp_smul_real hSmooth.2 hL₀, pow_two]
    exact mul_le_mul_of_nonneg_left (hSize.trans hSize') hL₀

theorem broad_label_soft_steps (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    {L b : ℕ → ℝ} {u : ℕ → Amp} (hu : BroadEntry c L b u) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => xNorm 1 (toEnergy c (u n))^2 * (1 + (R₀.d.windows.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    let y := fun n => toEnergy c (u n)
    BroadTimeSteps f S L b y y (fun n => (normAmp (y n))^2) := by
  obtain ⟨ε, hε, hSteps⟩ :=
    softBroadTimeSteps R₀ S hF hControl hLower hUpper hd₀ hRadial hRadialInv hOrders
  obtain ⟨_, M, hM, hProfile⟩ := broad_entry_soft_profile R₀.d.windows hu hs hsmall
  exact hSteps M hM hs (hProfile ε hε)


theorem broad_entry_soft_motion (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    (hOrder : QG.Scalar.Integration.JointOrders x.F f.radial)
    {L b : ℕ → ℝ} {u : ℕ → Amp} (hu : BroadEntry c L b u) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (R₀.d.windows.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (T : ℝ) :
    BroadMotion x S L (broadFrameLabel c L u) (broadFrameLabel c L (fun n => freeFlight T (u n)))
      (fun n => pulseRadialWait f (L n*T)) :=
  broad_label_soft_motion R₀ S hF hControl hLower hUpper hd₀ hRadial hRadialInv hOrders hOrder
    hu hs (hu.soft R₀.d.windows hs.1 (hs.2.mono_right nhdsWithin_le_nhds) hsmall) T

theorem broad_entry_soft_steps (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    {L b : ℕ → ℝ} {u : ℕ → Amp} (hu : BroadEntry c L b u) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (R₀.d.windows.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    let y := fun n => toEnergy c (u n)
    BroadTimeSteps f S L b y y (fun n => (normAmp (y n))^2) :=
  broad_label_soft_steps R₀ S hF hControl hLower hUpper hd₀ hRadial hRadialInv hOrders
    hu hs (hu.soft R₀.d.windows hs.1 (hs.2.mono_right nhdsWithin_le_nhds) hsmall)

end QG.Scalar.Dynamics.Radiation
