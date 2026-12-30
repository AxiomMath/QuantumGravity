import QG.Scalar.Laboratory.Communication.WorkingSpace.ColumnOrders
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowComparison
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowTests

/-! Departure comparisons for the single row and each adjoint product. -/

noncomputable section

open Filter Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

/-- Two successive comparisons on the covered sections give the two row
departures at a common date and scale. -/
theorem uniform_row_departures (k q D : ℕ) (r : ℝ) {δ : ℕ → ℝ} (hδ : RapidError δ) {I : Type} :
    let N := comparisonOrder q (D+1)+3
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} (S : Sectors x.H)
      {w : Field x} {ι : Type} {A : OscFrame w ι} {ε : ℝ}
      (U : Canonical.Timing.StockBand A j ε) {T : x.H.E →L[ℂ] FrameSpace x.H},
      BandReader x S j T → ∀ {τ : I → State x.H} {V : Set (Op x.H)} (k₀ : I)
        {t : ℝ}, t ∈ Icc (-physicalS j) (4*physicalS j) → ∀ ρ : State x.H,
      CoveredFrames U (N+8) τ V →
      (∀ Q ∈ returns V, UnitGraph S j k (afterRow U (τ k₀) Q t 0) (ENNReal.ofReal j)) →
      ColumnComparison U t (bareColumn ρ j t) (Canonical.Timing.lowColumn U (τ k₀) t)
        (rapidCost j (N+8)) →
      ColumnGraph x S k (bareColumn ρ j t) (ENNReal.ofReal ((j : ℝ)^D)) →
      ∀ {W Q : Op x.H}, Q ∈ V → RowTest x S j k (δ j) W Q →
      ColumnGraph x S (max r (k : ℝ)) (fun i => W (bareColumn ρ j t i))
        (ENNReal.ofReal ((j : ℝ)^D)) →
      RowDeparture U S q D r t ρ (τ k₀) W Q ∧
        ∀ W₂ Q₂ : Op x.H, Q₂ ∈ V → RowTest x S j k (δ j) W₂.adjoint Q₂.adjoint →
          ColumnGraph x S r (fun i => (W₂.adjoint * W) (bareColumn ρ j t i))
            (ENNReal.ofReal ((j : ℝ)^D)) →
          RowDeparture U S q D r t ρ (τ k₀) (W₂.adjoint * W) (Q₂.adjoint * Q) := by
  let N := comparisonOrder q (D+1)+3
  filter_upwards [eventually_ge_atTop (1 : ℕ), uniform_row_columnComparison k k D (N+4) hδ,
    uniform_row_columnComparison k k D N hδ] with j hj hFirst hSecond
  intro c x S w ι A ε U T hT τ V k₀ t ht ρ hCover hUnit hIn hGraph W Q hQ hTest hGraphOpen
  have hZero : |(0 : ℝ)| ≤ 5 * physicalS j := by rw [abs_zero]; unfold physicalS; positivity
  have hOne : (1 : Op x.H) ∈ returns V := mem_insert _ _
  have hQReturn : Q ∈ returns V := .inr (.inl hQ)
  have hFrameIn := hCover k₀ 1 hOne t ht 0 hZero
  have hUnitIn := hUnit 1 hOne
  rw [afterRow_one] at hFrameIn hUnitIn
  have hFrameOpen := hCover k₀ Q hQReturn t ht 0 hZero
  rw [afterRow, flight_zero] at hFrameOpen
  obtain ⟨W', hCommutes, hNorm, hPhysical, hOrdinary⟩ := hTest
  have hOpen := hFirst S U hT t _ _ W W' Q hCommutes hNorm hIn hFrameIn hFrameOpen hGraph
    hUnitIn hPhysical hOrdinary
  refine ⟨⟨hGraphOpen.lower (le_max_left _ _), hOpen.lower hj (show N ≤ N+4 by omega)⟩, ?_⟩
  intro W₂ Q₂ hQ₂ hTest₂ hGraphProduct
  have hProduct : Q₂.adjoint * Q ∈ returns V :=
    .inr (.inr ⟨(Q₂, Q), ⟨hQ₂, hQ⟩, rfl⟩)
  have hFrameProduct := hCover k₀ (Q₂.adjoint * Q) hProduct t ht 0 hZero
  rw [afterRow, flight_zero] at hFrameProduct
  have hUnitOpen := hUnit Q hQReturn
  rw [afterRow, flight_zero] at hUnitOpen
  obtain ⟨W₂', hCommutes₂, hNorm₂, hPhysical₂, hOrdinary₂⟩ := hTest₂
  have hOrder : N+4 ≤ N+8 := by omega
  have hOpenProduct := hSecond S U hT t _ _ W₂.adjoint W₂' Q₂.adjoint hCommutes₂ hNorm₂ hOpen
    (hFrameOpen.lower hj hOrder) (hFrameProduct.lower hj hOrder)
    (hGraphOpen.lower (le_max_right _ _)) hUnitOpen hPhysical₂ hOrdinary₂
  exact ⟨hGraphProduct, hOpenProduct⟩

theorem eventually_row_departures {c : Constants} {x : Realized c}
    (S : Sectors x.H) (k q D : ℕ) (r : ℝ) {δ : ℕ → ℝ} (hδ : RapidError δ) {I : Type} :
    let N := comparisonOrder q (D+1)+3
    ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {ι : Type} {A : OscFrame w ι} {ε : ℝ}
      (U : Canonical.Timing.StockBand A j ε) {T : x.H.E →L[ℂ] FrameSpace x.H},
      BandReader x S j T → ∀ {τ : I → State x.H} {V : Set (Op x.H)} (k₀ : I)
        {t : ℝ}, t ∈ Icc (-physicalS j) (4*physicalS j) → ∀ ρ : State x.H,
      CoveredFrames U (N+8) τ V →
      (∀ Q ∈ returns V, UnitGraph S j k (afterRow U (τ k₀) Q t 0) (ENNReal.ofReal j)) →
      ColumnComparison U t (bareColumn ρ j t) (Canonical.Timing.lowColumn U (τ k₀) t)
        (rapidCost j (N+8)) →
      ColumnGraph x S k (bareColumn ρ j t) (ENNReal.ofReal ((j : ℝ)^D)) →
      ∀ {W Q : Op x.H}, Q ∈ V → RowTest x S j k (δ j) W Q →
      ColumnGraph x S (max r (k : ℝ)) (fun i => W (bareColumn ρ j t i))
        (ENNReal.ofReal ((j : ℝ)^D)) →
      RowDeparture U S q D r t ρ (τ k₀) W Q ∧
        ∀ W₂ Q₂ : Op x.H, Q₂ ∈ V → RowTest x S j k (δ j) W₂.adjoint Q₂.adjoint →
          ColumnGraph x S r (fun i => (W₂.adjoint * W) (bareColumn ρ j t i))
            (ENNReal.ofReal ((j : ℝ)^D)) →
          RowDeparture U S q D r t ρ (τ k₀) (W₂.adjoint * W) (Q₂.adjoint * Q) := by
  filter_upwards [uniform_row_departures (I := I) k q D r hδ] with j hj
  exact hj (x := x) S

end QG.Scalar.Measurements.Laboratory
