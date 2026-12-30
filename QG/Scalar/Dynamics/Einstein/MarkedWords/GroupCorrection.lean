import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedShell

/-! Fit the sum of a retained column and its correction within the original norm. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter MeasureTheory Set ScalarModel ScalarModel.BH Boson
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false

/-- Enlarging the shell constant preserves the scale and the existing band or hard group. -/
theorem ResponsePropagationShell.mono {c : Constants} {C F A : ℝ} {n : ℕ} {k : Shell n}
    (h : ResponsePropagationShell c C A k) (hCF : C ≤ F) (hA : 0 ≤ A) :
    ResponsePropagationShell c F A k := by
  obtain ⟨d, hd, hPrice, hEnergy, hType⟩ := h
  have hd₀ := zero_le_one.trans hd
  refine ⟨d, hd, hPrice.trans (mul_le_mul_of_nonneg_right hCF hA),
    hEnergy.trans (mul_le_mul_of_nonneg_right hCF hd₀), ?_⟩
  have widen (s : ℝ) : C*d^s ≤ F*d^s := mul_le_mul_of_nonneg_right hCF (Real.rpow_nonneg hd₀ _)
  rcases hType with ⟨I, hOuter, hBand⟩ | ⟨I, hCount, hRest⟩
  · exact Or.inl ⟨I, hOuter.trans (widen _), hBand.trans (widen _)⟩
  · exact Or.inr ⟨I, hCount, hRest.trans (widen _)⟩

/-- Radial rescaling of the corrected column preserves the shell test and
costs at most the error already present in the sum before rescaling. -/
theorem response_group_correction {c : Constants} {x : Realized c} (S : Sectors x.H)
    {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∃ F ≥ (1 : ℝ), ∀ {R₀ : ℝ}, Real.exp 1 ≤ R₀ →
      ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (j : ℕ)
        (U : Unitary x.H x.H) (v a : x.H.E),
        (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
          ∃ (i : Fin 3) (l : ℤ), responseRetainedTest c C R₀ patch (i, j, l) k σ) →
        (∀ n, ∀ᵐ k ∂volume, S.wave n a k ≠ 0 → ResponsePropagationShell c D (r j) k) →
        ∃ z : x.H.E, ‖z‖ ≤ ‖v‖ ∧
          (∀ n, ∀ᵐ k ∂volume, S.wave n z k ≠ 0 → ResponsePropagationShell c F (r j) k) ∧
          ‖U v-z‖ ≤ 2*‖U v-v-a‖ := by
  obtain ⟨B, _, hRetained⟩ := response_retained_test_shell (c := c) hC
  let F := max B D
  refine ⟨F, hD.trans (le_max_right _ _), ?_⟩
  intro R₀ hR₀ patch j U v a hv ha
  let w := v + a
  let ρ : ℝ := if ‖w‖ ≤ ‖v‖ then 1 else ‖v‖ / ‖w‖
  let z : x.H.E := (ρ : ℂ) • w
  have hNorm : ‖z‖ ≤ ‖v‖ ∧ ‖w-z‖ ≤ ‖U v-w‖ := by
    by_cases h : ‖w‖ ≤ ‖v‖
    · simp only [z, ρ, ite_eq_left h, Complex.ofReal_one, one_smul, sub_self, norm_zero]
      exact ⟨h, norm_nonneg _⟩
    · have hlt := lt_of_not_ge h
      have hw : 0 < ‖w‖ := (norm_nonneg v).trans_lt hlt
      have hρ : ρ = ‖v‖ / ‖w‖ := by simp only [ρ, ite_eq_right h]
      have hρ₀ : 0 ≤ ρ := by rw [hρ]; positivity
      have hρ₁ : ρ ≤ 1 := by rw [hρ, div_le_one hw]; exact hlt.le
      have hMul : ρ * ‖w‖ = ‖v‖ := by rw [hρ, div_mul_cancel₀ _ hw.ne']
      have hzNorm : ‖z‖ = ‖v‖ := by
        change ‖(ρ : ℂ) • w‖ = ‖v‖
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ₀, hMul]
      refine ⟨hzNorm.le, ?_⟩
      calc
        _ = ‖((1 : ℂ) - (ρ : ℂ)) • w‖ := by rw [sub_smul, one_smul]
        _ = (1-ρ)*‖w‖ := by
          rw [norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr hρ₁)]
        _ = ‖w‖ - ‖v‖ := by rw [sub_mul, one_mul, hMul]
        _ = ‖w‖ - ‖U v‖ := by rw [U.norm_map]
        _ ≤ ‖w - U v‖ := norm_sub_norm_le _ _
        _ = _ := norm_sub_rev _ _
  refine ⟨z, hNorm.1, ?_, ?_⟩
  · intro n
    filter_upwards [hv n, ha n, S.wave_add n v a, S.wave_smul n (ρ : ℂ) w] with k hvk hak hAdd hSmul hz
    have hr := zero_le_one.trans (r_one_le j)
    by_cases ha₀ : S.wave n a k = 0
    · have hv₀ : S.wave n v k ≠ 0 := by
        intro hv₀
        apply hz
        change S.wave n z k = (ρ : ℂ) • S.wave n w k at hSmul
        change S.wave n w k = S.wave n v k + S.wave n a k at hAdd
        rw [hSmul, hAdd, hv₀, ha₀, add_zero, smul_zero]
      obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hv₀
      obtain ⟨i, l, hTest⟩ := hvk σ hσ
      exact (hRetained hR₀ patch (i, j, l) k σ hTest).mono (le_max_left _ _) hr
    · exact (hak ha₀).mono (le_max_right _ _) hr
  · calc
      _ ≤ ‖U v-w‖ + ‖w-z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖U v-w‖ + ‖U v-w‖ := add_le_add le_rfl hNorm.2
      _ = _ := by rw [show U v-v-a = U v-w by exact sub_sub _ _ _, two_mul]

end QG.Scalar.Fields
