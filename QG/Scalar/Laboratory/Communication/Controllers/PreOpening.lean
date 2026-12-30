import QG.Scalar.Laboratory.Communication.WorkingSpace.ColumnOrders
import QG.Scalar.Laboratory.Communication.Probes.SignedDates

/-! The incoming column comparison at all laboratory opening dates. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

/-- The unopened flight preserves rapid comparison with a loss of three
inverse powers, uniformly over the full interval and the covered column list. -/
theorem preOpening_of_price {c : Constants} {x : Realized c}
    {w : Field x} {I : Type} (N : ℕ) {j : ℕ} (hj : 2 ≤ j)
    {ι : Type} {A : OscFrame w ι} {ε : ℝ}
    (U : Canonical.Timing.StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    (hPrice : ∀ h : ℝ, |h| ≤ 5 * physicalS j →
      flightPrice U h (rapidCost j (N+3)) (rapidCost j (N+3)) ≤ rapidCost j N) :
      ∀ {τ : I → State x.H} {V : Set (Op x.H)}, CoveredFrames U (N+3) τ V →
      ∀ (k : I) (ρ : State x.H),
      ColumnComparison U (-physicalS j) ρ.vec
        (fun i X => packet U.E j X • (τ k).vec i) (rapidCost j (N+3)) →
      ∀ t ∈ Icc (-physicalS j) (4*physicalS j),
        ColumnComparison U t (bareColumn ρ j t) (Canonical.Timing.lowColumn U (τ k) t)
          (rapidCost j N) := by
  intro τ V hCover k ρ hIn t ht
  let h := t - -physicalS j
  have hNonneg : 0 ≤ h := sub_nonneg.mpr ht.1
  have hSpan : |h| ≤ 5 * physicalS j := by
    rw [abs_of_nonneg hNonneg]
    dsimp [h]
    linarith [ht.2]
  have hPath (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      FrameEstimate U.labels U.P
        (flight U (fun i X => packet U.E j X • (τ k).vec i) (h*s)) (rapidCost j (N+3)) := by
    let b := -physicalS j + h*s
    have hb : b ∈ Icc (-physicalS j) (4*physicalS j) := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg hNonneg hs.1), ?_⟩
      have hm : h*s ≤ h := mul_le_of_le_one_right hNonneg hs.2
      dsimp [b]
      dsimp [h] at hm
      linarith [ht.2]
    have hFrame := hCover k 1 (mem_insert _ _) b hb 0 (by rw [abs_zero]; unfold physicalS; positivity)
    rw [afterRow_one, ← flight_lowColumn, show b - -physicalS j = h*s by dsimp [b]; ring] at hFrame
    exact hFrame
  have hOut := signed_flight U hB hj hIn hPath
  rw [show -physicalS j + h = t by dsimp [h]; ring] at hOut
  change ColumnComparison U t (fun i => x.wait (c.length*h) (ρ.vec i))
    (flight U (fun i X => packet U.E j X • (τ k).vec i) h) (flightPrice U h (rapidCost j (N+3))
      (rapidCost j (N+3))) at hOut
  rw [show h = t - -physicalS j from rfl, flight_lowColumn, sub_neg_eq_add] at hOut
  exact hOut.enlarge (by simpa only [h, sub_neg_eq_add] using hPrice h hSpan)

theorem eventually_preOpening_columnComparison {c : Constants} {x : Realized c}
    (w : Field x) {I : Type} (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {ι : Type} {A : OscFrame w ι} {ε : ℝ}
      (U : Canonical.Timing.StockBand A j ε),
      U.B = QG.Scalar.Laboratory.LabTriangle.triangle → ‖U.d‖ ≤ (j : ℝ) →
      ∀ {τ : I → State x.H} {V : Set (Op x.H)}, CoveredFrames U (N+3) τ V →
      ∀ (k : I) (ρ : State x.H),
      ColumnComparison U (-physicalS j) ρ.vec
        (fun i X => packet U.E j X • (τ k).vec i) (rapidCost j (N+3)) →
      ∀ t ∈ Icc (-physicalS j) (4*physicalS j),
        ColumnComparison U t (bareColumn ρ j t) (Canonical.Timing.lowColumn U (τ k) t)
          (rapidCost j N) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_flightPrice (w := w) N]
    with j hj hPrice ι A ε U hB hD
  exact preOpening_of_price (I := I) N hj U hB (hPrice U hB hD)

end QG.Scalar.Measurements.Laboratory
