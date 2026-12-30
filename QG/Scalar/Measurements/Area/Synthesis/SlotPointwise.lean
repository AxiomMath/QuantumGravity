import QG.Scalar.Measurements.Area.Synthesis.SlotBudget

/-! The pointwise Gaussian approximation at the synthesis scales.
Ordinary jet bounds, small marked errors, and reconstructed slot bounds
are separate inputs. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

theorem slot_schedule {U R : ℝ} (hU : 16 ≤ U) (hR : 1 ≤ R) :
    0 < slotStep U R ∧ slotStep U R ≤ 1/2 ∧
      0 < slotSpacing U R ∧ slotSpacing U R ≤ Real.exp (-R/2) ∧
      Real.exp (-(U^16*R)/2) ≤ slotStep U R := by
  have hP : (4 : ℝ) ≤ U^16 := (by norm_num : (4 : ℝ) ≤ 16^16).trans
    (pow_le_pow_left₀ (by norm_num) hU _)
  have hPR : 4*R ≤ U^16*R := mul_le_mul_of_nonneg_right hP (by linarith)
  have hPR' : 16 ≤ U^16*R := by
    have hz : (16 : ℝ) ≤ U^16 := (by norm_num : (16 : ℝ) ≤ 16^16).trans
      (pow_le_pow_left₀ (by norm_num) hU _)
    exact hz.trans (le_mul_of_one_le_right (by positivity) hR)
  have hTwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  refine ⟨Real.exp_pos _, ?_, by unfold slotSpacing slotStep; positivity, ?_, ?_⟩
  · calc
      slotStep U R ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hPR'])
      _ ≤ _ := by rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; exact hTwo
  · unfold slotSpacing slotStep
    rw [← Real.exp_nat_mul]
    push_cast
    exact Real.exp_le_exp.mpr (by linarith only [hPR, hR])
  · apply Real.exp_le_exp.mpr
    linarith only [hPR']

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {k n : ℕ}

/-- The total finite-choice error on a good point covered by a mesh
cell, including removal of the exponential at the rounded centre. -/
theorem slot_gaussian_large_scale_error {U R C B L : ℝ}
    (hU : 16 ≤ U) (hR : 12*U^2 ≤ R) (hC : 16*C ≤ U^7)
    (hk : (k : ℝ) ≤ U) (hL : 0 ≤ L) (hB₁ : 1 ≤ B) (hB : B ≤ Real.exp U)
    (F : AffineQuadratic V) (a z : V) (r s : Fin k → Fin n → V)
    (w q : Fin k → ℂ) (c j : Fin k → Fin n → ℂ)
    (hDist : ‖z-a‖ ≤ slotSpacing U R)
    (hr : ∀ i m, ‖r i m‖ ≤ 1) (hs : ∀ i m, ‖s i m‖ ≤ 1)
    (hOrd : ‖F.slope a‖ ≤ 1/2) (hQuad : ‖F.hessian‖ ≤ 1/2)
    (hCentre : ‖F.value a‖ ≤ Real.exp (-R/2))
    (hJ : ∀ i m, ‖j i m‖ ≤ 2)
    (hFirst : ∀ i m, ‖F.slope a (r i m)‖ ≤ Real.exp (-(U^16*R)/2))
    (hOwn : ∀ i m, ‖F.hessian (r i m) (s i m) - j i m‖ ≤ Real.exp (-(U^16*R)/2))
    (hOff : ∀ i m t p, i ≠ t → ∀ b : Bool,
      ‖F.hessian (r i m) (if b then s t p else r t p)‖ ≤ Real.exp (-(U^16*R)/2))
    (hCoeff : (∏ i, (‖w i‖ + L * ∑ m, ‖c i m‖)) ≤ Real.exp (C*U^9*R))
    (hp : ∀ i, ‖reconstructedSlot L w c j i‖ ≤ B) (hq : ∀ i, ‖q i‖ ≤ B)
    (hFit : ∀ i, ‖reconstructedSlot L w c j i - q i‖ ≤ Real.exp (-U^4)) :
    let δ := slotStep U R
    ‖(∑ ν, slotChoiceWeight L w c ν *
      normalizedDifference δ (slotLegs ν)
        (fun D => Complex.exp (F.value (z + ∑ t ∈ D, δ • slotDirection r s ν t)))) - ∏ i, q i‖ ≤
      Real.exp (-U^2) / 2 := by
  intro δ
  have hR' : 6 ≤ R := by nlinarith only [hR, hU, sq_nonneg (U - 16)]
  obtain ⟨hδ, hδ₂, hρ, hρE, hEδ⟩ := slot_schedule hU (show 1 ≤ R by linarith)
  let ρ := slotSpacing U R
  let ε := Real.exp (-(U^16*R)/2)
  let ε' := ε + (1/2)*ρ + δ*(1/2)/2
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  have hρδ : ρ ≤ δ / 2 := by
    change slotStep U R ^ 2 ≤ slotStep U R / 2
    nlinarith only [mul_le_mul_of_nonneg_right hδ₂ hδ.le]
  have hρ₁ : ρ ≤ 1 := hρE.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hρsq : ρ^2 ≤ ρ := by nlinarith only [mul_le_mul_of_nonneg_right hρ₁ hρ.le]
  have hHalf : Real.exp (-R/2) ≤ Real.exp (-R/3) / 2 := by
    have hTwo : (2 : ℝ) ≤ Real.exp (R/6) := by
      have h := Real.add_one_le_exp (R/6)
      linarith only [h, hR']
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      Real.exp (-R/2) * 2 ≤ Real.exp (-R/2) * Real.exp (R/6) :=
        mul_le_mul_of_nonneg_left hTwo (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hρE' : ρ ≤ Real.exp (-R/2) := hρE
  have hCentre' : Real.exp (-R/2) + (1/2)*ρ + (1/2)*ρ^2/2 ≤ Real.exp (-R/3) := by
    linarith only [hρE', hρsq, hHalf, (Real.exp_pos (-R/2)).le]
  have hOne : Real.exp (-R/3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hExp : ‖Complex.exp (F.value z) - 1‖ ≤ 2 * Real.exp (-R/3) :=
    (F.centre_exp_error a z hρ.le hDist hOrd hQuad hCentre (hCentre'.trans hOne)).trans
      (mul_le_mul_of_nonneg_left hCentre' (by norm_num))
  have hExp' : ‖Complex.exp (F.value z)‖ ≤ 3 := by
    have h := norm_le_insert' (Complex.exp (F.value z)) (1 : ℂ)
    rw [norm_one] at h
    linarith only [h, hExp, hOne]
  have hε' : ε' ≤ 2 * δ := by
    dsimp only [ε']
    linarith only [hEδ, hρδ, show 0 ≤ δ from hδ.le]
  have hOrd' : (1/2 : ℝ) + (1/2)*ρ + δ*(1/2)/2 ≤ 2/2 := by
    linarith only [hδ₂, hρδ]
  let E := 3 * (2 : ℝ)^(2*k+(2*k)^2) *
    ((2*k : ℝ) * (ε' + δ*(2 : ℝ)^2) * (2 : ℝ)^(2*k) + δ * (2 : ℝ)^(2*k+1))
  have hδ₀ : 0 ≤ δ := hδ.le
  have hρ₀ : 0 ≤ ρ := hρ.le
  have hε₀' : 0 ≤ ε' := by dsimp only [ε']; positivity
  have hE₀ : 0 ≤ E := by dsimp only [E]; positivity
  have hRaw (ν : SlotChoice k n) :
      ‖normalizedDifference δ (slotLegs ν)
        (fun D => Complex.exp (F.value (z + ∑ t ∈ D, δ • slotDirection r s ν t))) -
        Complex.exp (F.value z) * ∏ p ∈ ownSlotPairs ν, slotPrincipal j ν p‖ ≤ E := by
    refine (slot_mixed_jet_error F a z r s j ν hr hs hρ.le hδ (by norm_num)
      (by linarith only [hδ₂]) hε hDist hQuad hOrd hOrd' (by norm_num)
      hJ hFirst hOwn hOff).trans ?_
    change ‖Complex.exp (F.value z)‖ * (2 : ℝ)^(2*k+(2*k)^2) *
      ((2*k : ℝ) * (ε' + δ*(2 : ℝ)^2) * (2 : ℝ)^(2*k) + δ * (2 : ℝ)^(2*k+1)) ≤ E
    dsimp only [E]
    gcongr
  have hMix := (mul_le_mul_of_nonneg_right hCoeff hE₀).trans
    (slot_mixed_large_scale_budget hU (by linarith) hC hk hε₀' hε')
  have hRec := slot_reconstruction_large_scale_budget hU hR hk hExp
    (show 0 ≤ B by linarith) hB (le_refl (Real.exp (-U^4)))
  exact (slot_gaussian_pointwise_error hL (F.value z) w c j q _ E hRaw
    hB₁ (Real.exp_pos _).le hp hq hFit).trans (slot_good_half_budget hU hMix hRec)

end QG.Scalar.Measurements.Area.Synthesis
