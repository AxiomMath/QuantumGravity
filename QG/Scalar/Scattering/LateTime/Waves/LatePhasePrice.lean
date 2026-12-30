import QG.Scalar.Scattering.LateTime.Waves.LatePhaseCompare

/-! The comparison at independent physical dates with a common power
of the incident scale. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

/-- Select the smaller participating scale to control both phase waves.
The constants in the resulting pairing bound depend only on the two
occupation cutoffs. -/
theorem late_phase_price (N M : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {c : Constants} {x : Realized c} {i j : Bool} {H d : ℕ}
      {t s σ τ a K : ℝ} {u v y z : x.H.E},
      18 ≤ H → d ≤ H → a ∈ Ioc 0 1 → 0 ≤ K → t ≤ 0 → 0 ≤ s →
      σ ∈ Ioc 0 (a^H) → τ ∈ Ioc 0 (a^H) → |t| = (σ^H)⁻¹ → |s| = (τ^H)⁻¹ →
      (i = true ∨ j = true) →
      ‖u‖ ≤ K → ‖v‖ ≤ K → ‖u-y‖ ≤ K*a^d → ‖v-z‖ ≤ K*a^d →
      LatePhaseWave x N i t (if i then σ⁻¹ else (a^H)⁻¹)
        (if i then (σ^(H-17))⁻¹ else (a^H)⁻¹) y →
      LatePhaseWave x M j s (if j then τ⁻¹ else (a^H)⁻¹)
        (if j then (τ^(H-17))⁻¹ else (a^H)⁻¹) z →
      ‖⟪v,u⟫_ℂ‖ ≤ (C+3*K^2)*a^d := by
  obtain ⟨C, hC, hCompare⟩ := late_phase_compare N M
  refine ⟨C, hC, ?_⟩
  intro c x i j H d t s σ τ a K u v y z hH hd ha hK ht hs hσ hτ htDate hsDate hMarked
    hu hv huy hvz hy hz
  let σMarked := if i then σ else a^H
  let τMarked := if j then τ else a^H
  let r := min σMarked τMarked
  let η := r^3
  let T := (r^H)⁻¹
  let D := r⁻¹
  let ε := K*a^d
  have hσMarked : σMarked ∈ Ioc 0 (a^H) := by
    cases i <;> simp [σMarked, hσ, pow_pos ha.1]
  have hτMarked : τMarked ∈ Ioc 0 (a^H) := by
    cases j <;> simp [τMarked, hτ, pow_pos ha.1]
  have hr : 0 < r := lt_min hσMarked.1 hτMarked.1
  have hrA : r ≤ a^H := (min_le_left _ _).trans hσMarked.2
  have hr₁ : r ≤ 1 := hrA.trans (pow_le_one₀ ha.1.le ha.2)
  have hη : η ∈ Ioc 0 1 := ⟨pow_pos hr _, pow_le_one₀ hr.le hr₁⟩
  have hT : 0 < T := inv_pos.mpr (pow_pos hr _)
  have hηpow : η^6 = r^18 := (pow_mul r 3 6).symm
  have hScale : 1 ≤ T*η^6 := by
    rw [hηpow]
    calc
      1 = T*r^H := (inv_mul_cancel₀ (pow_ne_zero _ hr.ne')).symm
      _ ≤ T*r^18 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr₁ hH) hT.le
  have hDateScale : (i = true ∧ r = σ) ∨ (j = true ∧ r = τ) := by
    cases i <;> cases j
    · simp at hMarked
    · exact Or.inr ⟨rfl, by simp [r, σMarked, τMarked, min_eq_right hτ.2]⟩
    · exact Or.inl ⟨rfl, by simp [r, σMarked, τMarked, min_eq_left hσ.2]⟩
    · rcases le_total σ τ with h | h
      · exact Or.inl ⟨rfl, by simp [r, σMarked, τMarked, min_eq_left h]⟩
      · exact Or.inr ⟨rfl, by simp [r, σMarked, τMarked, min_eq_right h]⟩
  have hLate : (i = true ∧ T ≤ -t) ∨ (j = true ∧ T ≤ s) := by
    rcases hDateScale with ⟨hi, hrσ⟩ | ⟨hj, hrτ⟩
    · refine Or.inl ⟨hi, le_of_eq ?_⟩
      dsimp only [T]
      rw [hrσ, ← htDate, abs_of_nonpos ht]
    · refine Or.inr ⟨hj, le_of_eq ?_⟩
      dsimp only [T]
      rw [hrτ, ← hsDate, abs_of_nonneg hs]
  have hL : D*(T*η^6) = (r^(H-17))⁻¹ := by
    rw [hηpow]
    dsimp only [D, T]
    field_simp [hr.ne', pow_ne_zero _ hr.ne']
    rw [← pow_add]
    congr 1
    omega
  have hrL : r^(H-17) ≤ r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr₁ (show 1 ≤ H-17 by omega)
  have hBounds (q : Bool) (ρ : ℝ) (hle : r ≤ (if q then ρ else a^H)) :
      (if q then ρ⁻¹ else (a^H)⁻¹) ≤ D ∧
        (if q then (ρ^(H-17))⁻¹ else (a^H)⁻¹) ≤ D*(T*η^6) := by
    rw [hL]
    by_cases hq : q = true
    · simp only [ite_eq_left hq] at hle ⊢
      exact ⟨inv_anti₀ hr hle, inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le hle _)⟩
    · simp only [ite_eq_right hq] at hle ⊢
      exact ⟨inv_anti₀ hr hle, inv_anti₀ (pow_pos hr _) (hrL.trans hle)⟩
  obtain ⟨hyD, hyL⟩ := hBounds i σ (min_le_left σMarked τMarked)
  obtain ⟨hzD, hzL⟩ := hBounds j τ (min_le_right σMarked τMarked)
  have hε : 0 ≤ ε := mul_nonneg hK (pow_nonneg ha.1.le _)
  have hPair : ‖⟪v,u⟫_ℂ‖ ≤ C*D^2*η + (2*K+ε)*ε :=
    hCompare ht hs hη hT hScale (inv_nonneg.mpr hr.le) hK hε hLate hu hv huy hvz
      (hy.mono hyD hyL) (hz.mono hzD hzL)
  have hOsc : D^2*η = r := by
    dsimp only [D, η]
    field_simp [hr.ne']
  have hRd : r ≤ a^d := hrA.trans (pow_le_pow_of_le_one ha.1.le ha.2 hd)
  have hεK : ε ≤ K := mul_le_of_le_one_right hK (pow_le_one₀ ha.1.le ha.2)
  calc
    _ ≤ C*D^2*η + (2*K+ε)*ε := hPair
    _ ≤ C*a^d + (2*K+K)*ε := by
      rw [mul_assoc C, hOsc]
      exact add_le_add (mul_le_mul_of_nonneg_left hRd hC)
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl hεK) hε)
    _ = _ := by dsimp only [ε]; ring

end QG.Scalar.Scattering
