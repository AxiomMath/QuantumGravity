import QG.Scalar.Fields.Newton.Spin.NewtonWickDyad
import QG.Scalar.Fields.Newton.Spin.NewtonWickGramBounds
import QG.Scalar.Fields.Newton.Spin.NewtonWickMargin

/-! The Taylor margin and the two Gram bounds on the active dyads. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay Geometry.Dirichlet
open Canonical.CellRegion (scale)
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary

set_option autoImplicit false
set_option maxRecDepth 8192

/-- The active mass collar puts each selected dyad in the range of the
Taylor margin and both scalar Gram bounds, uniformly on the energy interval. -/
theorem newton_active_wick {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A b ℓ C₀) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a b ℓ (d.windows.stage r) ≤ r)
    (hℓ : Tendsto ℓ atTop atTop) (hSmall : newtonTaylorBudget c * Real.sqrt a ≤ min 1 P.b₀)
    {E : ℝ} (hE : 0 < E) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → X 2 (toEnergy c f) →
      xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass * a) / 4 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L ^ (1 / 4 : ℝ) →
      let e := normAmp (toEnergy c f) ^ 2
      e ∈ Icc (E / 2) (2 * E) → ∀ i,
        movingOrderedWaitTaylorMassProfile c a (L / scale i * e) ≠ 0 →
        let j := d.windows.stage (scale i)
        let w := newtonDyadWick d a b ℓ f L i
        ∀ q, q = 1 ∨ q = 2 → |(w q).1| ≤ P.b₀ * a ^ 3 / 2 ∧
          |(w q).2.1| ≤ (4 * c.mass * a) ^ 3 + L ^ (-1 + 5 / 4096 : ℝ) ∧
          |(w q).2.2| ≤ (b j)⁻¹ * (4 * c.mass * a) ^ 3 + L ^ (-1 + 5 / 4096 : ℝ) := by
  have ha := A.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hMassScale := mul_pos hm ha
  let Klo := 4 * (c.mass * a) / (E / 2)
  let Khi := max 1 (4 * (2 * E) / (c.mass * a))
  have hKlo : 0 < Klo := by dsimp only [Klo]; positivity
  have hKhi : 1 ≤ Khi := le_max_left _ _
  have hScale : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hWidth : ∀ᶠ i in atTop, 1 ≤ ℓ (d.windows.stage (scale i)) :=
    (hℓ.comp (d.windows.unbounded.comp hScale)).eventually_ge_atTop 1
  have hControl : ∀ᶠ i in atTop, m ≤ i ∧ 1 ≤ ℓ (d.windows.stage (scale i)) ∧
      newtonWickCost c a b ℓ (d.windows.stage (scale i)) ≤ scale i :=
    (eventually_ge_atTop m).and (hWidth.and (hScale.eventually hCost))
  filter_upwards [newton_wick_gram_bounds S hFree ha b ℓ hKlo hKhi (half_pos hE),
    eventually_gt_atTop (0 : ℝ), near_dyad_tail (B := 2 * E) (half_pos hE) hMassScale hControl]
    with L hGram hL hTail
  intro f hf hfW hy hY h₁₇ e he i hMass j w q hq
  have hr : 1 ≤ scale i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hr₀ := zero_lt_one.trans_le hr
  have hCollar := movingOrderedWaitTaylorMassProfile_support c ha hMass
  have hLow : (5 / 8 : ℝ) * (c.mass * a) * scale i < L * e :=
    (lt_div_iff₀ hr₀).mp (by rw [← div_mul_eq_mul_div]; exact hCollar.1)
  have hHigh : L * e < (7 / 4 : ℝ) * (c.mass * a) * scale i :=
    (div_lt_iff₀ hr₀).mp (by rw [← div_mul_eq_mul_div]; exact hCollar.2)
  have hNear : L * e / 4 ≤ c.mass * a * scale i ∧ c.mass * a * scale i ≤ 4 * (L * e) := by
    have hPositive := mul_pos hMassScale hr₀
    exact ⟨by linarith only [hHigh, hPositive], by linarith only [hLow, hPositive]⟩
  obtain ⟨⟨hi, hWidth, hPaid⟩, hUpper⟩ := hTail e he i hNear
  have hj : P.first ≤ j := (P.onset i hi).choose
  have hLo : L ≤ Klo * scale i := by
    dsimp only [Klo]
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hE)]
    exact (mul_le_mul_of_nonneg_left he.1 hL.le).trans (by linarith only [hNear.1])
  have hHi : scale i ≤ Khi * L :=
    hUpper.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le)
  refine ⟨newton_wick_margin ha hSmall b ℓ j hWidth hL hr₀ hf hy hY hMass q, ?_⟩
  exact hGram hf hfW (amplitude_norm_of_X hy).1 h₁₇ he.1 j (P.start.trans hj)
    (P.lower j hj) (P.upper j hj) (P.widths j hj) hr hLo hHi hPaid hMass q hq

end QG.Scalar.Fields
