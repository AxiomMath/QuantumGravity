import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellWait
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRegularLimits
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRegularImpulse

/-! Composable shell steps of the actual non-placement maps. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Witness QG.Approximation
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

def ShiftNormalStep (c : Constants) (H : ℝ)
    (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ∀ {C C₀ ρ ρ' θ θ' δ α β η : ℝ}, 1 ≤ C → 1 ≤ C₀ →
    0 ≤ ρ → ρ < ρ' → ρ' < θ/10 → 0 < θ → θ < θ' → θ' < 1/10000 →
    0 < δ → 24/100 ≤ α → α+η ≤ 247/1000 → 143/1000 ≤ β-η → β ≤ 15/100 → 0 < η →
    ∃ C' ≥ C, ∀ {N : ℝ}, 0 ≤ N → ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
      ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ 1 → L ≤ d^(1/δ) → 1+L*t^2 ≤ d^(1-2*θ') →
      ShiftOuterStep c H (U L t) (K*d^(-N))
        (ShiftOuterFilling c C C d (if d ≤ L^8 then ρ else 0) θ' α β)
        (ShiftOuterFilling c C' C' d (if d ≤ L^8 then ρ' else 0) θ (α+η) (β-η)) ∧
      ShiftOuterStep c H (U L t) (K*d^(-N))
        (ShiftOuterHard c C C₀ d θ') (ShiftOuterHard c C C₀ d θ)

variable {c : Constants} {H H' : ℝ}
variable {U V : ℝ → ℝ → Unitary completedHilbert completedHilbert}

open private outside_mono from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns

theorem shiftOuterFilling_widen {C D d ρ ρ' θ θ' α α' β β' : ℝ}
    (hd : 1 ≤ d) (hC : 0 ≤ C) (hD : 0 ≤ D) (hρ : ρ ≤ ρ') (hθ : θ ≤ θ') (hα : α ≤ α') (hβ : β' ≤ β)
    {v : completedHilbert.E} (hv : ShiftOuterFilling c C D d ρ θ' α β v) :
    ShiftOuterFilling c C D d ρ' θ α' β' v := by
  intro n
  refine (hv n).mono fun k hk σ hσ => ?_
  obtain ⟨⟨hl, hu⟩, hb⟩ := hk σ hσ
  have hp {a b : ℝ} (h : a ≤ b) : d^a ≤ d^b := Real.rpow_le_rpow_of_exponent_le hd h
  have hBand : Icc (d^(-α)/D) (D*d^(-β)) ⊆ Icc (d^(-α')/D) (D*d^(-β')) :=
    Icc_subset_Icc (div_le_div_of_nonneg_right (hp (neg_le_neg hα)) hD)
      (mul_le_mul_of_nonneg_left (hp (neg_le_neg hβ)) hD)
  exact ⟨⟨(div_le_div_of_nonneg_right (hp (by linarith)) hC).trans hl,
    hu.trans (mul_le_mul_of_nonneg_left (hp (by linarith)) hC)⟩,
    (outside_mono c hBand k).trans (hb.trans (hp (by linarith)))⟩

theorem shiftOuterHard_weaken {C C₀ d θ θ' : ℝ} (hd : 1 ≤ d) (hθ : θ ≤ θ')
    {v : completedHilbert.E} (hv : ShiftOuterHard c C C₀ d θ' v) :
    ShiftOuterHard c C C₀ d θ v := by
  intro n
  refine (hv n).mono fun k hk σ hσ => ?_
  obtain ⟨hg, he, ho⟩ := hk σ hσ
  exact ⟨hg, he, ho.trans (Real.rpow_le_rpow_of_exponent_le hd (by linarith))⟩

namespace ShiftNormalStep

theorem threshold (h : ShiftNormalStep c H U) (hH : H ≤ H') : ShiftNormalStep c H' U := by
  intro C C₀ ρ ρ' θ θ' δ α β η hC hC₀ hρ hρGap hρθ hθ hGap hθ' hδ hα hα' hβ hβ' hη
  obtain ⟨C', hC', hs⟩ := h hC hC₀ hρ hρGap hρθ hθ hGap hθ' hδ hα hα' hβ hβ' hη
  refine ⟨C', hC', ?_⟩
  intro N hN
  obtain ⟨K, hK, hs⟩ := hs hN
  exact ⟨K, hK, hs.mono fun _ hs _ _ hL ht hLd hShift =>
    ⟨(hs hL ht hLd hShift).1.threshold hH, (hs hL ht hLd hShift).2.threshold hH⟩⟩

/-- The intermediate shell parameters split each strict margin in half.
The hard interval stays at its original C even when the filling interval widens. -/
theorem trans (hU : ShiftNormalStep c H U) (hV : ShiftNormalStep c H V) :
    ShiftNormalStep c H (fun L t => (U L t).trans (V L t)) := by
  intro C C₀ ρ ρ' θ θ' δ α β η hC hC₀ hρ hρGap hρθ hθ hGap hθ' hδ hα hα' hβ hβ' hη
  let r := (ρ+ρ')/2
  let q := (θ+θ')/2
  let a := η/2
  have hr : ρ < r := by dsimp [r]; linarith
  have hr' : r < ρ' := by dsimp [r]; linarith
  have hq : θ < q := by dsimp [q]; linarith
  have hq' : q < θ' := by dsimp [q]; linarith
  have ha : 0 < a := half_pos hη
  have hαa : α+a+a = α+η := by dsimp [a]; ring
  have hβa : β-a-a = β-η := by dsimp [a]; ring
  have hαm : α+a ≤ 247/1000 := by dsimp [a]; linarith
  have hβm : 143/1000 ≤ β-a := by dsimp [a]; linarith
  obtain ⟨D, hD, h₁⟩ := hU hC hC₀ hρ hr
    (by linarith : r < q/10) (hθ.trans hq) hq' hθ' hδ hα hαm hβm hβ' ha
  obtain ⟨C', hC', h₂⟩ := hV (hC.trans hD) hC₀ (hρ.trans hr.le) hr' hρθ hθ hq (hq'.trans hθ')
    hδ (show 24/100 ≤ α+a by linarith) (hαa.le.trans hα') (hβ.trans hβa.ge)
    (show β-a ≤ 15/100 by linarith) ha
  obtain ⟨_, _, h₃⟩ := hV hC hC₀ (hρ.trans hr.le) hr' hρθ hθ hq (hq'.trans hθ')
    hδ hα hαm hβm hβ' ha
  refine ⟨C', hD.trans hC', ?_⟩
  intro N hN
  obtain ⟨K₁, hK₁, h₁⟩ := h₁ hN
  obtain ⟨K₂, hK₂, h₂⟩ := h₂ hN
  obtain ⟨K₃, hK₃, h₃⟩ := h₃ hN
  refine ⟨K₁+K₂+K₃, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h₁, h₂, h₃] with d hd h₁ h₂ h₃
  intro L t hL ht hLd hShift
  have hShift' : 1+L*t^2 ≤ d^(1-2*q) :=
    hShift.trans (Real.rpow_le_rpow_of_exponent_le hd (by linarith))
  obtain ⟨hF₁, hH₁⟩ := h₁ hL ht hLd hShift
  have hF₂ := (h₂ hL ht hLd hShift').1
  have hH₂ := (h₃ hL ht hLd hShift').2
  rw [hαa, hβa] at hF₂
  refine ⟨(hF₁.trans (V := V L t) hF₂ (by positivity)).error_mono ?_,
    (hH₁.trans (V := V L t) hH₂ (by positivity)).error_mono ?_⟩
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end ShiftNormalStep
end QG.Scalar.Dynamics.Radiation
