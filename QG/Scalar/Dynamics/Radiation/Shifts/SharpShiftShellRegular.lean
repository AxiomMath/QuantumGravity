import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRegularLimits
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRegularImpulse

/-! The actual regular rotation in both chronological orders. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

private theorem regular_three_errors {K a b f d N : ℝ} (hd : 0 < d) (h : a+b+f ≤ K) :
    a*d^(-N)+b*d^(-N)+f*d^(-N) ≤ K*d^(-N) := by
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hd.le _)

private theorem regular_filling_compose {c : Constants} {H : ℝ}
    {V₀ V₁ Q : Unitary completedHilbert completedHilbert}
    (h₀ : ShiftRegularFillingPropagation c H V₀)
    (h₁ : ShiftRegularFillingPropagation c H V₁)
    (hQ : ShiftOuterFillingPropagation c H Q 81 81) :
    ShiftRegularFillingPropagation c H ((V₀.trans V₁).trans Q) := by
  intro C ρ θ θ' α β η hC hρ hρθ hθ hGap hθ' hα₁ hα₂ hβ₁ hβ₂ hη
  let t₁ := (2*θ'+θ)/3
  let t₂ := (θ'+2*θ)/3
  have ht₀ : θ < t₂ := by dsimp only [t₂]; linarith
  have ht₁ : t₂ < t₁ := by dsimp only [t₁,t₂]; linarith
  have ht₂ : t₁ < θ' := by dsimp only [t₁]; linarith
  have hPos₂ := hθ.trans ht₀
  have hPos₁ := hPos₂.trans ht₁
  have hSmall₁ := ht₂.trans hθ'
  have hSmall₂ := ht₁.trans hSmall₁
  have hρ₁ : ρ < t₁/10 := by linarith
  have hρ₂ : ρ < t₂/10 := by linarith
  let e := η/2
  have he : 0 < e := half_pos hη
  have hαe : α+e+e = α+η := by dsimp only [e]; ring
  have hβe : β-e-e = β-η := by dsimp only [e]; ring
  have hαₑ : α+e ≤ 247/1000 := by dsimp only [e]; linarith
  have hβₑ : 143/1000 ≤ β-e := by dsimp only [e]; linarith
  have hαₗ : 24/100 ≤ α+e := by linarith
  have hβᵤ : β-e ≤ 15/100 := by linarith
  have hα'' : α+e+e ≤ 247/1000 := hαe.le.trans hα₂
  have hβ'' : 143/1000 ≤ β-e-e := hβ₁.trans hβe.ge
  obtain ⟨F₁, hF₁, hf₀⟩ := h₀ hC hρ hρ₁ hPos₁ ht₂ hθ' hα₁ hαₑ hβₑ hβ₂ he
  obtain ⟨F₂, hF₂, hf₁⟩ := h₁ (hC.trans hF₁) hρ hρ₂ hPos₂ ht₁ hSmall₁ hαₗ hα'' hβ'' hβᵤ he
  have hC81 : 1 ≤ 81*C := by linarith
  obtain ⟨J₁, hJ₁, hr₁⟩ := h₁ hC81 hρ hρ₂ hPos₂ ht₁ hSmall₁ hα₁ hαₑ hβₑ hβ₂ he
  obtain ⟨J₂, hJ₂, hr₀⟩ := h₀ (hC81.trans hJ₁) hρ hρθ hθ ht₀ hSmall₂ hαₗ hα'' hβ'' hβᵤ he
  let C' := max (81*F₂) J₂
  have hC' : C ≤ C' := calc
    C ≤ 81*C := by linarith
    _ ≤ J₂ := hJ₁.trans hJ₂
    _ ≤ C' := le_max_right _ _
  refine ⟨C', hC', ?_⟩
  intro N hN
  obtain ⟨K₀, hK₀, hf₀⟩ := hf₀ hN
  obtain ⟨K₁, hK₁, hf₁⟩ := hf₁ hN
  obtain ⟨K₂, hK₂, hfQ⟩ := hQ (C := F₂) (θ := θ) (θ' := t₂) (α := α+η) (β := β-η)
    (hC.trans (hF₁.trans hF₂)) hρ hρθ hθ ht₀ hSmall₂ (by linarith) hα₂ hβ₁ (by linarith) hN
  obtain ⟨L₀, hL₀, hrQ⟩ := hQ (C := C) (θ := t₁) (θ' := θ') (α := α) (β := β)
    hC hρ hρ₁ hPos₁ ht₂ hθ' hα₁ (by linarith) (by linarith) hβ₂ hN
  obtain ⟨L₁, hL₁, hr₁⟩ := hr₁ hN
  obtain ⟨L₂, hL₂, hr₀⟩ := hr₀ hN
  let K := K₀+K₁+K₂+L₀+L₁+L₂
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hf₀, hf₁, hfQ, hrQ, hr₁, hr₀]
    with d hd hf₀ hf₁ hfQ hrQ hr₁ hr₀ sign
  have hd₀ := zero_lt_one.trans_le hd
  have hF (v) (hv : ShiftOuterFilling c (81*F₂) (81*F₂) d ρ θ (α+η) (β-η) v) :
      ShiftOuterFilling c C' C' d ρ θ (α+η) (β-η) v :=
    shiftOuterFilling_mono hd₀ (by linarith) (by linarith)
      (le_max_left _ _) (le_max_left _ _) hv
  have hJ (v) (hv : ShiftOuterFilling c J₂ J₂ d ρ θ (α+e+e) (β-e-e) v) :
      ShiftOuterFilling c C' C' d ρ θ (α+η) (β-η) v := by
    rw [hαe, hβe] at hv
    exact shiftOuterFilling_mono hd₀ (by linarith) (by linarith)
      (le_max_right _ _) (le_max_right _ _) hv
  cases sign
  · have h := ((hrQ false).trans (V := V₁.symm) (hr₁ false) (by positivity)).trans
      (V := V₀.symm) ((hr₀ false).to_weaker hJ) (by positivity)
    exact h.error_mono (regular_three_errors hd₀ (by dsimp only [K]; linarith))
  · have hf₁ := hf₁ true
    rw [hαe, hβe] at hf₁
    have h := ((hf₀ true).trans (V := V₁) hf₁ (by positivity)).trans
      (V := Q) ((hfQ true).to_weaker hF) (by positivity)
    exact h.error_mono (regular_three_errors hd₀ (by dsimp only [K]; linarith))

private theorem regular_hard_compose {c : Constants} {H : ℝ}
    {V₀ V₁ Q : Unitary completedHilbert completedHilbert}
    (h₀ : ShiftOuterHardPropagation c H V₀)
    (h₁ : ShiftOuterHardPropagation c H V₁)
    (hQ : ShiftOuterHardPropagation c H Q) :
    ShiftOuterHardPropagation c H ((V₀.trans V₁).trans Q) := by
  intro C C₀ θ θ' N hC hC₀ hθ hGap hθ' hN
  let t₁ := (2*θ'+θ)/3
  let t₂ := (θ'+2*θ)/3
  have ht₀ : θ < t₂ := by dsimp only [t₂]; linarith
  have ht₁ : t₂ < t₁ := by dsimp only [t₁,t₂]; linarith
  have ht₂ : t₁ < θ' := by dsimp only [t₁]; linarith
  have hPos₂ := hθ.trans ht₀
  have hPos₁ := hPos₂.trans ht₁
  have hSmall₁ := ht₂.trans hθ'
  have hSmall₂ := ht₁.trans hSmall₁
  obtain ⟨K₀, hK₀, hf₀⟩ := h₀ hC hC₀ hPos₁ ht₂ hθ' hN
  obtain ⟨K₁, hK₁, hf₁⟩ := h₁ hC hC₀ hPos₂ ht₁ hSmall₁ hN
  obtain ⟨K₂, hK₂, hfQ⟩ := hQ hC hC₀ hθ ht₀ hSmall₂ hN
  obtain ⟨L₀, hL₀, hrQ⟩ := hQ hC hC₀ hPos₁ ht₂ hθ' hN
  obtain ⟨L₂, hL₂, hr₀⟩ := h₀ hC hC₀ hθ ht₀ hSmall₂ hN
  let K := K₀+K₁+K₂+L₀+L₂
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hf₀, hf₁, hfQ, hrQ, hr₀] with d hd hf₀ hf₁ hfQ hrQ hr₀ sign
  have hd₀ := zero_lt_one.trans_le hd
  cases sign
  · have h := ((hrQ false).trans (V := V₁.symm) (hf₁ false) (by positivity)).trans
      (V := V₀.symm) (hr₀ false) (by positivity)
    exact h.error_mono (regular_three_errors hd₀ (by dsimp only [K]; linarith))
  · have h := ((hf₀ true).trans (V := V₁) (hf₁ true) (by positivity)).trans
      (V := Q) (hfQ true) (by positivity)
    exact h.error_mono (regular_three_errors hd₀ (by dsimp only [K]; linarith))

/-- The two colours and the outer word act on the original registered rotation. -/
theorem sharp_shift_shell_regular {c : Constants} {N j₀ : ℕ} {ε H : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube 25 ε j₀ W)
    (Q : FactorMap (elementaryBoundary c)) (hQ : ShiftOuterPropagation c H Q.map) :
    ∃ H' ≥ max H (1 : ℝ),
      ShiftOuterHardPropagation c H' (Z.regular Q).map ∧
      ShiftRegularFillingPropagation c H' (Z.regular Q).map := by
  let H' := max (max H 1) (c.length*(6/(2 : ℝ)^Z.window.d))
  have hHH : H ≤ H' := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨V, hZ, hV⟩ := sharp_shift_shell_inner_colour Z (H := H') (le_max_right _ _)
  have hQFill : ShiftOuterFillingPropagation c H' Q.map 81 81 := by
    intro C ρ θ θ' α β N hC hρ hρθ hθ hGap hθ' hα₁ hα₂ hβ₁ hβ₂ hN
    obtain ⟨K, hK, h⟩ := hQ.1 hC hρ hρθ hθ hGap hθ' hα₁ hα₂ hβ₁ hβ₂ hN
    exact ⟨K, hK, h.mono fun _ hd sign => (hd sign).threshold hHH⟩
  refine ⟨H', le_max_left _ _, ?_⟩
  change ShiftOuterHardPropagation c H' (Z.inner.map.trans Q.map) ∧
    ShiftRegularFillingPropagation c H' (Z.inner.map.trans Q.map)
  rw [hZ]
  exact ⟨regular_hard_compose (hV 0).2 (hV 1).2 (ShiftOuterHardPropagation.threshold hQ.2 hHH),
    regular_filling_compose (hV 0).1 (hV 1).1 hQFill⟩

/-- One threshold for the regular rotation and both signs of the fixed annular impulse. -/
theorem sharp_shift_shell_regular_and_impulse {c : Constants} {N j₀ : ℕ} {ε H : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube 25 ε j₀ W)
    (Q : FactorMap (elementaryBoundary c)) (hQ : ShiftOuterPropagation c H Q.map)
    (A : Shear c) {f : Amp} (hf : Annular f) :
    ∃ H' ≥ max H (1 : ℝ),
      ShiftOuterHardPropagation c H' (Z.regular Q).map ∧
      ShiftRegularFillingPropagation c H' (Z.regular Q).map ∧
      ShiftPhysicalImpulsePropagation c H' A f := by
  obtain ⟨Hreg, hHreg, hHard, hFill⟩ := sharp_shift_shell_regular Z Q hQ
  obtain ⟨H', hH', hImpulse⟩ := sharp_shift_shell_physical_impulse A hf Hreg
  have h := (le_max_left Hreg (1 : ℝ)).trans hH'
  exact ⟨H', hHreg.trans h, hHard.threshold h, hFill.threshold h, hImpulse⟩

end QG.Scalar.Dynamics.Radiation
