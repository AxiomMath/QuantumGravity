import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowPotentials

/-! Compact bounds for the pulled-back monopole and dipole remainders. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The low-mode remainders stay continuous and bounded on the compact pullback domain. -/
theorem stationLowRemainder {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    {P : SeedDiamondRawInputs e z τ b} (L : SeedMasterLowChart P)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {K : Set QuotientPoint} (hK : IsCompact K)
    {Q : QuotientPoint → QuotientPoint} {s u : QuotientPoint → ℝ}
    (hQ : ContinuousOn Q K) (hs : ContinuousOn s K)
    (hSub : MapsTo Q K (L.U ×ˢ L.I))
    (hA : ∀ p ∈ K, 0 < p.2 → 0 < (Q p).2 ∧
      (1+p.2^2*u p)/p.2^2 = s p * P.fields.k (Q p) / (Q p).2^2) :
    ∃ R₀ R₁ : QuotientPoint → ℝ, ContinuousOn R₀ K ∧ ContinuousOn R₁ K ∧
      ∃ C ≥ (1:ℝ), (∀ p ∈ K, |R₀ p| ≤ C ∧ |R₁ p| ≤ C) ∧
      ∀ p ∈ K, 0 < p.2 →
        -(s p)*seedMonopolePotential P (Q p) =
          2*(1+p.2^2*u p)/p.2^2 + R₀ p ∧
        -(s p)*seedMasterPolarPotential P 2 (Q p) 1 1 =
          12*(1+p.2^2*u p)/p.2^2 + R₁ p := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hPotentials⟩ := L.seedMaster_lowPotentials hχ hz
  let R₀ : QuotientPoint → ℝ := fun p => -(s p) * B₀ (Q p)
  let R₁ : QuotientPoint → ℝ := fun p => -(s p) * B₁ (Q p)
  have hR₀ : ContinuousOn R₀ K := hs.neg.mul (hB₀.continuousOn.comp hQ hSub)
  have hR₁ : ContinuousOn R₁ K := hs.neg.mul (hB₁.continuousOn.comp hQ hSub)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hR₀
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hR₁
  refine ⟨R₀, R₁, hR₀, hR₁, max 1 (max C₀ C₁), le_max_left _ _, ?_, ?_⟩
  · intro p hp
    simpa only [Real.norm_eq_abs] using
      And.intro ((hC₀ p hp).trans ((le_max_left C₀ C₁).trans (le_max_right (1 : ℝ) _)))
        ((hC₁ p hp).trans ((le_max_right C₀ C₁).trans (le_max_right (1 : ℝ) _)))
  · intro p hp hpPos
    obtain ⟨hPos, hAngle⟩ := hA p hp hpPos
    obtain ⟨hMono, hDipole⟩ := hPotentials (Q p) ⟨(hSub hp).1, (hSub hp).2, hPos⟩
    dsimp only [R₀, R₁]
    constructor
    · rw [mul_div_assoc, hAngle, ← hMono]
      ring
    · rw [mul_div_assoc, hAngle, ← hDipole]
      ring

end QG.Scalar.Measurements.Stations
