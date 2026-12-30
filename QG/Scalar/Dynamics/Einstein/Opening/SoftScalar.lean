import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

/-! Relative energy comparison for soft centres on a fixed finite plane. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Geometry
open QG.Scalar.Geometry.Dirichlet (freeEnergy_eq_normAmp_sq)
open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian

set_option autoImplicit false

/-- A relative amplitude error on a normalized soft ray gives a uniform
relative error in the scalar energy. -/
theorem relative_soft_scalar (c : Constants) {n : ℕ} (z : Fin n → Label) :
    ∀ δ > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ u ∈ Submodule.span ℝ (Set.range z),
      freeEnergy u = 1 → ∀ b : ℝ, 0 < b → b ≤ τ → ∀ y : Amp, Amplitude y →
        normAmp (y - energyData c (b • u)) ≤ τ * b →
        |normAmp y ^ 2 - (einsteinChart c).energy (b • u)| ≤ δ * b ^ 2 := by
  intro δ hδ
  obtain ⟨r, hr, C, hC, hCubic⟩ := Fields.finitePlane_chart_energy_cubic c z
  let τ := min (r / 2) (min 1 (δ / (3 + C)))
  have hDenom : 0 < 3 + C := by positivity
  have hτ : 0 < τ := lt_min (half_pos hr) (lt_min zero_lt_one (div_pos hδ hDenom))
  have hτ₁ : τ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hPrice : τ * (3 + C) ≤ δ :=
    (le_div_iff₀ hDenom).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨τ, hτ, ?_⟩
  intro u hu hUnit b hb hbτ y hy hClose
  have hbNear : |b| < r := by
    rw [abs_of_pos hb]
    exact (hbτ.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  let w := energyData c (b • u)
  have hw : Amplitude w := energyData_amplitude c (b • u)
  have hwNorm : normAmp w = b := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hb.le).mp
    change normAmp (energyData c (b • u)) ^ 2 = b ^ 2
    rw [← freeEnergy_eq_normAmp_sq c (b • u), freeEnergy_smul, hUnit, mul_one]
  have hNormDiff : |normAmp y - normAmp w| ≤ normAmp (y - w) := by
    rw [← ampLp_norm hy, ← ampLp_norm hw, ← ampLp_norm (amplitude_sub hy hw), ampLp_sub hy hw]
    exact abs_norm_sub_norm_le _ _
  have hNormSum : normAmp y + normAmp w ≤ 3 * b := by
    have hDiff := (le_abs_self _).trans (hNormDiff.trans hClose)
    have hSmall := mul_le_mul_of_nonneg_right hτ₁ hb.le
    linarith only [hDiff, hSmall, hwNorm]
  have hSq : |normAmp y ^ 2 - b ^ 2| ≤ 3 * (τ * b ^ 2) := by
    have hNonneg : 0 ≤ normAmp y + normAmp w :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc
      _ = |(normAmp y - normAmp w) * (normAmp y + normAmp w)| := by rw [hwNorm]; ring_nf
      _ = |normAmp y - normAmp w| * (normAmp y + normAmp w) := by
        rw [abs_mul, abs_of_nonneg hNonneg]
      _ ≤ τ * b * (3 * b) :=
        mul_le_mul (hNormDiff.trans hClose) hNormSum hNonneg (mul_nonneg hτ.le hb.le)
      _ = 3 * (τ * b ^ 2) := by ring
  have hEnergy : |b ^ 2 - (einsteinChart c).energy (b • u)| ≤ C * (τ * b ^ 2) := by
    rw [abs_sub_comm]
    calc
      _ ≤ C * |b| ^ 3 := hCubic u hu hUnit b hbNear
      _ = C * (b * b ^ 2) := by rw [abs_of_pos hb]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbτ (sq_nonneg b)) hC.le
  calc
    _ ≤ |normAmp y ^ 2 - b ^ 2| + |b ^ 2 - (einsteinChart c).energy (b • u)| := abs_sub_le ..
    _ ≤ 3 * (τ * b ^ 2) + C * (τ * b ^ 2) := add_le_add hSq hEnergy
    _ = (τ * (3 + C)) * b ^ 2 := by ring
    _ ≤ δ * b ^ 2 := mul_le_mul_of_nonneg_right hPrice (sq_nonneg b)

end QG.Scalar.Dynamics.Einstein
