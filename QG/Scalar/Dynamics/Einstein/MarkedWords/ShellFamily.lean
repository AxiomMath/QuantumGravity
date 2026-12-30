import QG.Scalar.Dynamics.Radiation.Shifts.ShiftBlock
import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftEligible

/-! The response probes and short secants have the same physical
length and a real coefficient of absolute value at most its reciprocal.
Only the TT events above the incident threshold need to be carried. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

structure ProbePoint where
  L : ℝ
  b : ℝ
  hL : 1 ≤ L
  hb : |b| ≤ L⁻¹

abbrev ProbeFamily := ProbePoint → Unitary completedHilbert completedHilbert

/-- Fixed ratios for the total energy, strict margins for the outside
energy and band edges. The hard test includes the actual patch. -/
def ShellFamily (c : Constants) (U : ProbeFamily) : Prop :=
  ∀ {C C₀ θ θ' α β η : ℝ}, 1 ≤ C → 1 ≤ C₀ →
    0 < θ → θ < θ' → θ' < 1/10000 →
    24/100 ≤ α → α+η ≤ 247/1000 → 143/1000 ≤ β-η → β ≤ 15/100 → 0 < η →
    ∃ D ≥ C, ∀ N ≥ (0:ℝ), ∀ᶠ d : ℝ in atTop, ∀ a : ProbePoint,
      ShiftOuterStep c (d^(3/20:ℝ)) (U a) (d^(-N))
        (ShiftOuterFilling c C C d 0 θ' α β)
        (ShiftOuterFilling c D D d 0 θ (α+η) (β-η)) ∧
      ∀ P : SpinShellObservable Prop, ShiftExterior c (impulseHardThreshold C₀ d) P →
        ShiftOuterStep c (d^(3/20:ℝ)) (U a) (d^(-N))
          (fun v => ShiftOuterHard c C C₀ d θ' v ∧ Supported (base c) v (fun _ k σ => P.value k σ))
          (fun v => ShiftOuterHard c C C₀ d θ v ∧ Supported (base c) v (fun _ k σ => P.value k σ))

variable {c : Constants} {U V : ProbeFamily}

theorem ShellFamily.trans (h : ShellFamily c U) (g : ShellFamily c V) :
    ShellFamily c (fun a => (U a).trans (V a)) := by
  intro C C₀ θ θ' α β η hC hC₀ hθ hGap hθ' hα hα' hβ hβ' hη
  let q := (θ+θ')/2
  let t := η/2
  have hq : θ < q := by dsimp [q]; linarith
  have hq' : q < θ' := by dsimp [q]; linarith
  have ht : 0 < t := half_pos hη
  have ha : α+t+t = α+η := by dsimp [t]; ring
  have hb : β-t-t = β-η := by dsimp [t]; ring
  have hm : α+t ≤ 247/1000 := by linarith
  have hn : 143/1000 ≤ β-t := by linarith
  obtain ⟨D,hD,h₁⟩ := h hC hC₀ (hθ.trans hq) hq' hθ' hα hm hn hβ' ht
  obtain ⟨F,hF,h₂⟩ := g (hC.trans hD) hC₀ hθ hq (hq'.trans hθ')
    (show 24/100 ≤ α+t by linarith) (ha.le.trans hα') (hβ.trans hb.ge)
    (show β-t ≤ 15/100 by linarith) ht
  obtain ⟨_,_,h₃⟩ := g hC hC₀ hθ hq (hq'.trans hθ') hα hm hn hβ' ht
  refine ⟨F,hD.trans hF,fun N hN => ?_⟩
  have hN' : 0 ≤ N+1 := by positivity
  filter_upwards [h₁ _ hN',h₂ _ hN',h₃ _ hN',eventually_ge_atTop (2:ℝ)] with d h₁ h₂ h₃ hd a
  have hd₁ : 1 ≤ d := by linarith
  have he : d^(-(N+1)) + d^(-(N+1)) ≤ d^(-N) := by
    rw [← two_mul]
    exact shift_absorb_dyad hd₁ hd
  have hf : 0 ≤ d^(-(N+1)) := Real.rpow_nonneg (zero_le_one.trans hd₁) _
  have hg := (h₂ a).1
  rw [ha,hb] at hg
  exact ⟨((h₁ a).1.trans (V := V a) hg hf).error_mono he,fun P hP =>
    (((h₁ a).2 P hP).trans (V := V a) ((h₃ a).2 P hP) hf).error_mono he⟩

/-- Use Theorem 4 at scale one and time 1/L. Every fixed TT threshold is eventually below
the moving threshold, uniformly in the length. -/
theorem shell_family_of_motion {W : ℝ → Unitary completedHilbert completedHilbert}
    (h : ShiftShellMotion c (fun _ t => W t⁻¹)) :
    ShellFamily c (fun a => W a.L) := by
  obtain ⟨H,h,g⟩ := h
  intro C C₀ θ θ' α β η hC hC₀ hθ hGap hθ' hα hα' hβ hβ' hη
  obtain ⟨D,hD,step⟩ := h hC hC₀ (le_refl (0:ℝ)) (show 0 < θ/20 by positivity)
    (by linarith) hθ hGap hθ' zero_lt_one hα hα' hβ hβ' hη
  refine ⟨D,hD,fun N hN => ?_⟩
  have hN' : 0 ≤ N+1 := by positivity
  obtain ⟨B,_,fill⟩ := step hN'
  obtain ⟨K,_,hard⟩ := g hC hC₀ hθ hGap hθ' zero_lt_one hN'
  filter_upwards [fill,hard,eventually_gt_atTop (1:ℝ),eventually_ge_atTop B,
    eventually_ge_atTop K,(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20)).eventually_ge_atTop H,
    (tendsto_rpow_atTop (show 0 < 1-2*θ' by linarith)).eventually_ge_atTop 2]
    with d h₁ h₂ hd hB hK hH hClock a
  have ht : |a.L⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans a.hL))]
    exact inv_le_one_of_one_le₀ a.hL
  have hShift : 1+1*(a.L⁻¹)^2 ≤ d^(1-2*θ') := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs,one_pow] at hs
    linarith only [hs,hClock]
  have hL : 1 ≤ d^(1/(1:ℝ)) := by simpa only [div_one,Real.rpow_one] using hd.le
  have hWide : ¬ d ≤ (1:ℝ)^8 := by simpa only [one_pow] using hd.not_ge
  have hf := ((h₁ le_rfl ht hL hShift).1.threshold hH).error_mono (shift_absorb_dyad hd.le hB)
  simp only [ite_eq_right hWide,inv_inv] at hf
  refine ⟨hf,fun P hP => ?_⟩
  simpa only [inv_inv] using
    ((h₂ le_rfl ht hL hShift P hP).threshold hH).error_mono (shift_absorb_dyad hd.le hK)

theorem ShellFamily.refl (c : Constants) :
    ShellFamily c (fun _ => LinearIsometryEquiv.refl ℂ _) :=
  shell_family_of_motion (W := fun _ => LinearIsometryEquiv.refl ℂ _) (ShiftShellMotion.refl c)

end QG.Scalar.Dynamics.Radiation
