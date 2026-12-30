import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauWindow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEnergyBins

/-! Exact transfer widths for both spectral cuts of the assembled shell. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

/-- The two ordered physical averages have transfer supports of radii
`2*wE` and `2*wSq` on the respective additive spectra, for any original
bounded operator. The second average preserves the first transfer bound. -/
theorem wickVertexShellOrdered_transfer {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    {wE wSq : ℝ} (hE : 0 < wE) (hSq : 0 < wSq) (T : Op H) :
    let E := (S.fock ħ).energy
    let Sq := (relativeEntry_countSquareEnergy ħ).spectral S
    let M := relativeEntry_countOrderedAverages E Sq wE wSq T wickVertexPlateauWindow_integrable
    (∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
      (∀ x ∈ p, ∀ y ∈ q, 2*wE ≤ |x-y|) → (E.P p).comp (M.comp (E.P q)) = 0) ∧
    (∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
      (∀ x ∈ p, ∀ y ∈ q, 2*wSq ≤ |x-y|) → (Sq.P p).comp (M.comp (Sq.P q)) = 0) := by
  intro E Sq M
  have hFourier {w : ℝ} (hw : 0 < w) {x y : ℝ} (hxy : 2*w ≤ |x-y|) :
      (∫ t, wickVertexPlateauWindow t * wave t ((x-y)/w)) = 0 := by
    apply wickVertexPlateauWindow_zero
    rwa [abs_div, abs_of_pos hw, le_div_iff₀ hw]
  constructor
  · intro p q hp hq hSep
    have hZero := relativeEntry_countAverage_transfer E wE T wickVertexPlateauWindow_integrable hp hq
      (fun x hx y hy => hFourier hE (hSep x hx y hy))
    change (E.P p).comp ((relativeEntry_countOrderedAverages E Sq wE wSq T
      wickVertexPlateauWindow_integrable).comp (E.P q)) = 0
    rw [relativeEntry_countOrderedAverages, relativeEntry_countAverage_compression _ _ _ _ _
      wickVertexPlateauWindow_integrable (relativeEntry_countEnergySquare_commutes S hp)
      (relativeEntry_countEnergySquare_commutes S hq), hZero, relativeEntry_countAverage_zero]
  · intro p q hp hq hSep
    exact relativeEntry_countAverage_transfer Sq wSq
      (relativeEntry_countAverage E wE T wickVertexPlateauWindow_integrable)
      wickVertexPlateauWindow_integrable hp hq (fun x hx y hy => hFourier hSq (hSep x hx y hy))

end QG.Scalar.Fields
