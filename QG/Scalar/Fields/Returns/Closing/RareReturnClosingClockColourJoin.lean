import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourSoftWindow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative

/-! The chronological join of the two spectator windows. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private boundedAdd from QG.Spectral.Continuous

/-- A later, smaller forbidden momentum band is still empty after the
first colour. Split that output by the intermediate energy cap and
send its strict tail through the second colour by unitarity. -/
theorem rareReturn_closing_colour_join {H : Hilbert}
    (S : Sectors H) (ħ : ℝ) {B₀ B₁ : Set Space3}
    (hB₀ : MeasurableSet B₀) (hB₁ : MeasurableSet B₁) (hSub : B₁ ⊆ B₀)
    (V₀ V₁ : Unitary H H) {d a b e₀ e₁ : ℝ} (he₁ : 0 ≤ e₁) :
    let E := (S.fock ħ).energy
    let P₀ := ((relativeEntry_countBandNumber B₀ hB₀).spectral S).P (Iio 1)
    let P₁ := ((relativeEntry_countBandNumber B₁ hB₁).spectral S).P (Iio 1)
    (∀ v, P₀ (V₀ v) = V₀ (P₀ v)) →
    (∀ v, P₀ v = v → E.P (Iic d) v = v → ‖E.P (Ioi a) (V₀ v)‖ ≤ e₀*‖v‖) →
    (∀ v, P₁ v = v → E.P (Iic a) v = v → ‖E.P (Ioi b) (V₁ v)‖ ≤ e₁*‖v‖) →
    ∀ v, E.P (Iic d) v = v →
      ‖E.P (Ioi b) ((V₀.trans V₁) v)‖ ≤
        (e₀+e₁)*‖P₀ v‖ + ‖v - P₀ v‖ := by
  intro E P₀ P₁ hV₀ h₀ h₁ v hv
  let Q := E.P (Iic a)
  let R := E.P (Ioi a)
  let T := E.P (Ioi b)
  have hP₀ (u : H.E) : P₀ (P₀ u) = P₀ u := by
    let N := (relativeEntry_countBandNumber B₀ hB₀).spectral S
    have h := N.inter (Iio 1) (Iio 1) measurableSet_Iio measurableSet_Iio
    rw [inter_self] at h
    exact (DFunLike.congr_fun h u).symm
  have hFix : E.P (Iic d) (P₀ v) = P₀ v := by
    unfold P₀
    rw [← boundedInd _ measurableSet_Iio, ← boundedInd E measurableSet_Iic]
    rw [← wickVertexDyadic_energyShell_commute S ħ _ (indBB measurableSet_Iio)
      (indBB measurableSet_Iic), boundedInd E measurableSet_Iic, hv]
  let w := V₀ (P₀ v)
  have hw₀ : P₀ w = w := (hV₀ (P₀ v)).trans (congrArg V₀ (hP₀ v))
  have hw₁ : P₁ w = w := by
    have he := DFunLike.congr_fun (wickVertexDyadic_annularVacuum_absorb S hB₁ hB₀ hSub).1 w
    change P₁ (P₀ w) = P₀ w at he
    rwa [hw₀] at he
  have hQ : Q (Q w) = Q w :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (le_rfl (a := a))).1 w
  have hPQ : P₁ (Q w) = Q w := by
    unfold P₁ Q
    rw [← boundedInd _ measurableSet_Iio, ← boundedInd E measurableSet_Iic,
      wickVertexDyadic_energyShell_commute S ħ _ (indBB measurableSet_Iio) (indBB measurableSet_Iic),
      boundedInd _ measurableSet_Iio, hw₁]
  have hSum : Q w + R w = w := by
    have h : ind (Iic a) + ind (Ioi a) = (1 : ℝ → ℂ) := by
      ext x
      by_cases hx : x ≤ a
      · simp [ind, hx, not_lt.mpr hx]
      · simp [ind, hx, lt_of_not_ge hx]
    change E.P (Iic a) w + E.P (Ioi a) w = w
    rw [← boundedInd E measurableSet_Iic, ← boundedInd E measurableSet_Ioi,
      ← boundedAdd E (indBB measurableSet_Iic) (indBB measurableSet_Ioi), h, boundedOne]
  have hT (u : H.E) : ‖T (V₁ u)‖ ≤ ‖u‖ :=
    ((fromSpectral E).toEvents.contract measurableSet_Ioi (V₁ u)).trans_eq (V₁.norm_map u)
  have hLow : ‖T (V₁ (Q w))‖ ≤ e₁ * ‖P₀ v‖ := (h₁ (Q w) hPQ hQ).trans
    (mul_le_mul_of_nonneg_left (((fromSpectral E).toEvents.contract measurableSet_Iic w).trans_eq
      (V₀.norm_map (P₀ v))) he₁)
  have hHigh : ‖T (V₁ (R w))‖ ≤ e₀ * ‖P₀ v‖ :=
    (hT (R w)).trans (h₀ (P₀ v) (hP₀ v) hFix)
  have hBand : ‖T (V₁ w)‖ ≤ (e₀+e₁)*‖P₀ v‖ := by
    calc
      _ = ‖T (V₁ (Q w)) + T (V₁ (R w))‖ := by rw [← map_add, ← map_add, hSum]
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hLow hHigh).trans_eq (by ring))
  have heq : v = P₀ v + (v-P₀ v) := by abel
  calc
    _ = ‖T (V₁ w) + T (V₁ (V₀ (v-P₀ v)))‖ := by
      change ‖T (V₁ (V₀ v))‖ = _
      conv_lhs => rw [heq]
      rw [map_add V₀, map_add V₁, map_add T]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hBand
      ((hT (V₀ (v-P₀ v))).trans_eq (V₀.norm_map _)))

end QG.Scalar.Fields
