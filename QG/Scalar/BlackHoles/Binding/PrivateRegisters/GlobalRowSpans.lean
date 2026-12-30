import QG.Scalar.BlackHoles.Binding.PrivateRegisters.MarkerRows

/-! Orthogonality of all sufficiently large canonical rows from the
proved marker separation and an ordinary-energy enclosure for each section. -/

noncomputable section
open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale rowSpan)

namespace QG.Scalar.Binding.GlobalRowSpans

/-- The ordinary energy interval used to distinguish distant fourth-power scales. -/
def energyWindow (C : ℝ) (m : ℕ) : Set ℝ :=
  Set.Icc (C * (scale m) ^ (5 / 3 : ℝ) / 4) (2 * C * (scale m) ^ (5 / 3 : ℝ))

/-- The upper endpoint of the smaller row lies strictly below the lower
endpoint of the larger row once its fourth root has doubled. -/
theorem energyWindow_disjoint {C : ℝ} (hC : 0 < C) {m k : ℕ}
    (hm : 0 < m) (hmk : 2 * m ≤ k) : Disjoint (energyWindow C m) (energyWindow C k) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hscale : 0 < scale m := pow_pos hm' 4
  have horder : (2 * (m : ℝ)) ≤ k := by exact_mod_cast hmk
  have hscale_order : 16 * scale m ≤ scale k := by
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * m) horder 4
    simpa only [scale, mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] using hp
  have hpow16 : (16 : ℝ) ≤ (16 : ℝ) ^ (5 / 3 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
        (by norm_num : (1 : ℝ) ≤ 5 / 3)
  have hgap : 16 * (scale m) ^ (5 / 3 : ℝ) ≤ (scale k) ^ (5 / 3 : ℝ) := by
    calc
      _ ≤ (16 : ℝ) ^ (5 / 3 : ℝ) * (scale m) ^ (5 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hpow16 (Real.rpow_nonneg hscale.le _)
      _ = (16 * scale m) ^ (5 / 3 : ℝ) := (Real.mul_rpow (by norm_num) hscale.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hscale_order (by norm_num)
  have hendpoints : 2 * C * (scale m) ^ (5 / 3 : ℝ) < C * (scale k) ^ (5 / 3 : ℝ) / 4 := by
    have hpositive := mul_pos hC (Real.rpow_pos_of_pos hscale (5 / 3 : ℝ))
    have hgap' := mul_le_mul_of_nonneg_left hgap hC.le
    nlinarith only [hpositive, hgap']
  exact Set.disjoint_left.mpr fun _ hmemb hkemb => (hmemb.2.trans_lt hendpoints).not_ge hkemb.1

section Rows

variable {c : Constants} {x : Realized c} {radius : Radius} (p : Body.Calibration radius)

/-- The same ordinary-energy bounds hold on every nonzero pointwise section
coefficient of every row above the supplied floor. -/
def SectionEnergyEnclosure (x : Realized c) (C : ℝ) (first : ℕ) : Prop :=
  ∀ m ≥ first, ∀ (copy hard : Bool) (n : ℕ) (U : Set ℝ) (g : Space3 → Sector n)
    (w : Shell (n + 3)) (σ : Spins (n + 3)),
    Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0 →
    Body.energy c w ∈ energyWindow C m

/-- Comparable scales use the marker, and the other pairs use the two
ordinary-energy windows. Neither argument depends on the hard flag. -/
theorem sectionWavesApart {C : ℝ} (hC : 0 < C) {first : ℕ}
    (enclosure : SectionEnergyEnclosure p x C first) {m k : ℕ}
    (hm : max 1024 first ≤ m) (hk : max 1024 first ≤ k)
    {b₁ b₂ : Bool} (hdiff : (m, b₁) ≠ (k, b₂)) : MarkerRows.SectionWavesApart p x m k b₁ b₂ := by
  intro n hard₁ hard₂ U₁ U₂ g₁ g₂ w σ h₁ h₂
  have hlow_m := (le_max_left 1024 first).trans hm
  have hlow_k := (le_max_left 1024 first).trans hk
  by_cases hnear : m ≤ 2 * k ∧ k ≤ 2 * m
  · exact MarkerRows.sectionWave_apart p hlow_m hlow_k hnear.1 hnear.2 hdiff h₁ h₂
  · have e₁ := enclosure m ((le_max_right 1024 first).trans hm) b₁ hard₁ n U₁ g₁ w σ h₁
    have e₂ := enclosure k ((le_max_right 1024 first).trans hk) b₂ hard₂ n U₂ g₂ w σ h₂
    by_cases hmk : m ≤ 2 * k
    · exact Set.disjoint_left.mp (energyWindow_disjoint hC (by omega) (by omega)) e₁ e₂
    · exact Set.disjoint_left.mp (energyWindow_disjoint hC (by omega) (by omega)) e₂ e₁

/-- Above both floors, all distinct scale and copy labels have orthogonal
closed row spans, for arbitrary price sets. -/
theorem rowSpan_orthogonal {C : ℝ} (hC : 0 < C) {first : ℕ}
    (enclosure : SectionEnergyEnclosure p x C first) {m k : ℕ}
    (hm : max 1024 first ≤ m) (hk : max 1024 first ≤ k)
    {b₁ b₂ : Bool} (hdiff : (m, b₁) ≠ (k, b₂))
    {U₁ U₂ : Set ℝ} {u v : x.H.E} (hu : u ∈ rowSpan x p m b₁ U₁)
    (hv : v ∈ rowSpan x p k b₂ U₂) : ⟪u, v⟫_ℂ = 0 :=
  MarkerRows.rowSpan_orthogonal_of_sectionWave_apart p
    (sectionWavesApart p hC enclosure hm hk hdiff) hu hv

/-- Specialization to the common coefficient from the body calibration. -/
theorem calibrated_rowSpan_orthogonal {first : ℕ}
    (enclosure : SectionEnergyEnclosure p x (p.κ ^ (-8 / 3 : ℝ)) first) {m k : ℕ}
    (hm : max 1024 first ≤ m) (hk : max 1024 first ≤ k)
    {b₁ b₂ : Bool} (hdiff : (m, b₁) ≠ (k, b₂))
    {U₁ U₂ : Set ℝ} {u v : x.H.E} (hu : u ∈ rowSpan x p m b₁ U₁)
    (hv : v ∈ rowSpan x p k b₂ U₂) : ⟪u, v⟫_ℂ = 0 :=
  rowSpan_orthogonal p (Real.rpow_pos_of_pos p.price.1 _) enclosure hm hk hdiff hu hv

end Rows

end QG.Scalar.Binding.GlobalRowSpans
