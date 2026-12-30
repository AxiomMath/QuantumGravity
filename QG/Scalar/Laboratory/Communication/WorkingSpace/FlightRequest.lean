import QG.Scalar.Laboratory.Communication.WorkingSpace.PreflightLists

/-! One compact test for H, including unopened packets and the
ordinary adjoint returns on the same projection. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab
open private mixedList mixedList_continuous mixedList_high from QG.Scalar.Laboratory.Communication.WorkingSpace.PreflightLists

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {H : Hilbert} {c : Constants} {x : Realized c} {j : ℕ}

/-- Identity, all offered rows, and all adjoint products. -/
def returns (V : Set (Op H)) : Set (Op H) :=
  insert 1 (V ∪ (fun p : Op H × Op H => p.1.adjoint * p.2) '' (V ×ˢ V))

theorem returns_compact {V : Set (Op H)} (h : IsCompact V) : IsCompact (returns V) := by
  refine (h.union ((h.prod h).image ?_)).insert 1
  exact (ContinuousLinearMap.adjoint.continuous.comp continuous_fst).mul continuous_snd

theorem returns_norm {V : Set (Op H)} (h : ∀ R ∈ V, ‖R‖ ≤ 1) :
    ∀ R ∈ returns V, ‖R‖ ≤ 1 := by
  rintro R (rfl | hR | ⟨⟨Q,B⟩, ⟨hQ,hB⟩, rfl⟩)
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  · exact h R hR
  · refine (norm_mul_le Q.adjoint B).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h Q hQ)).trans (h B hB)

def flightRequest (D : Labels x j) (hj : 2 ≤ j) (E : Envelopes)
    (d : Op x.H) (hs : IsSelfAdjoint d) (hd : ‖d‖ ≤ physicalS j)
    {I : Type} [Finite I] (τ : I → State x.H) {V : Set (Op x.H)} (hV : IsCompact V) :
    Request x.H j where
  kernel := interaction D hj d
  bounded := ⟨interaction_selfAdjoint D hj hs, (interaction_norm D hj d).trans hd⟩
  lists := ⋃ k, mixedList D hj E d (τ k) ''
    (returns V ×ˢ Icc (-physicalS j) (4 * physicalS j) ×ˢ Icc (-(5*physicalS j)) (5*physicalS j))
  compact := isCompact_iUnion fun k =>
    ((returns_compact hV).prod (isCompact_Icc.prod isCompact_Icc)).image
      (mixedList_continuous D hj E d (τ k))

variable {w : Field x} {ι : Type} {A : OscFrame w ι} {ε : ℝ}
  {U : Canonical.Timing.StockBand A j ε}
  {I : Type} [Finite I] {τ : I → State x.H} {V : Set (Op x.H)}

theorem flightRequest_miss (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {hj : 2 ≤ j} {hs : IsSelfAdjoint U.d} {hd : ‖U.d‖ ≤ physicalS j} {hV : IsCompact V}
    (hCover : (flightRequest U.labels hj U.E U.d hs hd τ hV).Covers U.P)
    (k : I) {R : Op x.H} (hR : R ∈ returns V)
    {t h : ℝ} (ht : t ∈ Icc (-physicalS j) (4 * physicalS j)) (hSpan : |h| ≤ 5 * physicalS j)
    (b : ℕ → x.H.E) (hb : ∀ i, highColumn U.labels (afterRow U (τ k) R t h i) (b i)) :
    projectionMiss U.P b ≤ ENNReal.ofReal ((physicalS j)^(-4 : ℤ)) := by
  let z := mixedList U.labels hj U.E U.d (τ k) (R,t,h)
  have hz : b = ⇑z := funext fun i =>
    highColumn_eq (hb i) (mixedList_high U hB hj (τ k) R t h i)
  rw [hz]
  exact hCover z (mem_iUnion.mpr ⟨k, (R,t,h), ⟨hR, ht, abs_le.mp hSpan⟩, rfl⟩)

theorem afterRow_one (U : Canonical.Timing.StockBand A j ε) (σ : State x.H) (t : ℝ) :
    afterRow U σ 1 t 0 = Canonical.Timing.lowColumn U σ t := by
  rw [afterRow, flight_zero]
  rfl

theorem flightRequest_before_miss (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {hj : 2 ≤ j} {hs : IsSelfAdjoint U.d} {hd : ‖U.d‖ ≤ physicalS j} {hV : IsCompact V}
    (hCover : (flightRequest U.labels hj U.E U.d hs hd τ hV).Covers U.P)
    (k : I) {t : ℝ} (ht : t ∈ Icc (-physicalS j) (4 * physicalS j))
    (b : ℕ → x.H.E) (hb : ∀ i, highColumn U.labels (Canonical.Timing.lowColumn U (τ k) t i) (b i)) :
    projectionMiss U.P b ≤ ENNReal.ofReal ((physicalS j)^(-4 : ℤ)) := by
  have hSpan : |(0 : ℝ)| ≤ 5 * physicalS j := by rw [abs_zero]; unfold physicalS; positivity
  apply flightRequest_miss hB hCover k (mem_insert _ _) ht hSpan
  rwa [afterRow_one]

end QG.Scalar.Measurements.Laboratory
