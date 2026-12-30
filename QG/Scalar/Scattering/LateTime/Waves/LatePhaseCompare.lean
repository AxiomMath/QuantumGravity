import QG.Scalar.Scattering.LateTime.Waves.LatePhaseInner

/-! Control the pairing of two physical waves from their finite phase
approximations at independent dates. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

/-- A common variation bound at a participating date controls the phase
pairing. The Hilbert norm errors enter by two applications of Cauchy–Schwarz. -/
theorem late_phase_compare (N M : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {c : Constants} {x : Realized c} {i j : Bool}
      {t s T η D K ε : ℝ} {u v a b : x.H.E},
      t ≤ 0 → 0 ≤ s → η ∈ Ioc (0 : ℝ) 1 → 0 < T → 1 ≤ T*η^6 →
      0 ≤ D → 0 ≤ K → 0 ≤ ε → ((i = true ∧ T ≤ -t) ∨ (j = true ∧ T ≤ s)) →
      ‖u‖ ≤ K → ‖v‖ ≤ K → ‖u-a‖ ≤ ε → ‖v-b‖ ≤ ε →
      LatePhaseWave x N i t D (D*(T*η^6)) a →
      LatePhaseWave x M j s D (D*(T*η^6)) b →
      ‖⟪v,u⟫_ℂ‖ ≤ C*D^2*η + (2*K+ε)*ε := by
  obtain ⟨C, hC, hInner⟩ := late_phase_inner N M
  refine ⟨C, hC, ?_⟩
  intro c x i j t s T η D K ε u v a b ht hs hη hT hScale hD hK hε hLate
    hu hv hua hvb ha hb
  have hL : 0 ≤ D*(T*η^6) := mul_nonneg hD (mul_nonneg hT.le (pow_nonneg hη.1.le _))
  have hMod : D*(T*η^6)*(1/(T*η^5)) ≤ D*η := le_of_eq (by
    field_simp [hT.ne', hη.1.ne'])
  have hPair : ‖⟪b,a⟫_ℂ‖ ≤ C*D^2*η :=
    hInner ht hs hT hη hScale hD hL hMod hLate ha hb
  have hB : ‖b‖ ≤ K+ε := calc
    _ = ‖v-(v-b)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖v‖ + ‖v-b‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hv hvb
  have hRight : ‖⟪b,u-a⟫_ℂ‖ ≤ (K+ε)*ε :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hB hua (norm_nonneg _) (add_nonneg hK hε))
  have hLeft : ‖⟪v-b,u⟫_ℂ‖ ≤ ε*K :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hvb hu (norm_nonneg _) hε)
  have he : ⟪v,u⟫_ℂ = ⟪b,a⟫_ℂ + (⟪b,u-a⟫_ℂ + ⟪v-b,u⟫_ℂ) := by
    simp only [inner_sub_right, inner_sub_left]
    ring
  rw [he]
  calc
    _ ≤ ‖⟪b,a⟫_ℂ‖ + (‖⟪b,u-a⟫_ℂ‖ + ‖⟪v-b,u⟫_ℂ‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ C*D^2*η + ((K+ε)*ε + ε*K) := add_le_add hPair (add_le_add hRight hLeft)
    _ = _ := by ring

end QG.Scalar.Scattering
