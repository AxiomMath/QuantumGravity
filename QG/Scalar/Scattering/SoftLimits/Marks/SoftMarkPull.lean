import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChart
import QG.Scalar.Scattering.Trees.Expansion.FastTreePull

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private planeTriple_ne_zero_ae from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private def softMarkPairLinear (cross last : Bool) :
    (Shell 2 × Space3) →ₗ[ℝ] (Space3 × Space3) where
  toFun z := softMarkPair cross last z.1 z.2
  map_add' z w := by
    cases cross <;> cases last <;> apply Prod.ext <;> simp [softMarkPair] <;> abel
  map_smul' a z := by
    cases cross <;> cases last <;> apply Prod.ext <;> simp [softMarkPair, smul_add, smul_sub]

/-- Both momentum pairs at the marked endpoints pull back Lebesgue null sets. -/
theorem softMark_pair_pull (cross last : Bool) :
    Measure.QuasiMeasurePreserving
      (fun z : Shell 2 × Space3 => softMarkPair cross last z.1 z.2) volume volume := by
  let L := softMarkPairLinear cross last
  have hL : Function.Surjective L := by
    rintro ⟨u, v⟩
    change ∃ z : Shell 2 × Space3, softMarkPair cross last z.1 z.2 = (u, v)
    cases cross <;> cases last
    · refine ⟨(![u + v, 0], u), ?_⟩
      apply Prod.ext <;> simp [softMarkPair]
    · exact ⟨(![u, v], 0), rfl⟩
    · exact ⟨(![0, v], u), rfl⟩
    · refine ⟨(![u + v, 0], u), ?_⟩
      apply Prod.ext <;> simp [softMarkPair]
  have : Measure.IsAddHaarMeasure ((volume : Measure (Shell 2)).prod (volume : Measure Space3)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Shell 2)) (volume : Measure Space3)
  change Measure.QuasiMeasurePreserving L volume volume
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  obtain ⟨d, _, hd⟩ := L.exists_map_addHaar_eq_smul_addHaar
    ((volume : Measure (Shell 2)).prod (volume : Measure Space3))
    ((volume : Measure Space3).prod volume) hL
  change Measure.map L ((volume : Measure (Shell 2)).prod (volume : Measure Space3)) ≪
    (volume : Measure Space3).prod volume
  rw [hd]
  exact Measure.AbsolutelyContinuous.rfl.smul_left d

/-- The first pair and either of the two remaining momenta pull back null sets. -/
theorem softMark_slot_pull (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    Measure.QuasiMeasurePreserving
      (fun k : Shell 4 => ((![k 0, k 1] : Shell 2), k i)) volume volume := by
  let L : Shell 4 →ₗ[ℝ] Shell 2 × Space3 :=
    { toFun := fun k => (![k 0, k 1], k i)
      map_add' := fun k q => Prod.ext (by funext l; fin_cases l <;> rfl) rfl
      map_smul' := fun a k => Prod.ext (by funext l; fin_cases l <;> rfl) rfl }
  have hL : Function.Surjective L := by
    rintro ⟨q, p⟩
    change ∃ k : Shell 4, ((![k 0, k 1] : Shell 2), k i) = (q, p)
    rcases hi with rfl | rfl
    · exact ⟨![q 0, q 1, p, 0], Prod.ext (by funext l; fin_cases l <;> rfl) rfl⟩
    · exact ⟨![q 0, q 1, 0, p], Prod.ext (by funext l; fin_cases l <;> rfl) rfl⟩
  have : Measure.IsAddHaarMeasure ((volume : Measure (Shell 2)).prod (volume : Measure Space3)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Shell 2)) (volume : Measure Space3)
  change Measure.QuasiMeasurePreserving L volume volume
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  obtain ⟨d, _, hd⟩ := L.exists_map_addHaar_eq_smul_addHaar volume
    ((volume : Measure (Shell 2)).prod volume) hL
  rw [hd]
  exact Measure.AbsolutelyContinuous.rfl.smul_left d

private theorem softMark_reverse_pull {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Z : α → Space3 × Space3} (hZ : Measure.QuasiMeasurePreserving Z μ volume)
    (reverse : Bool) :
    Measure.QuasiMeasurePreserving (fun k => if reverse then (Z k).swap else Z k) μ volume := by
  cases reverse
  · exact hZ
  · exact Measure.measurePreserving_swap.quasiMeasurePreserving.comp hZ

/-- The product of the two marked vertices has the moving subsequence property
in either of the two copies of the integrated momentum. -/
theorem softMark_moving (cross : Bool) (X Y : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    FastTreeMoving (fun j k => softMarkProduct cross X Y c D j (a j) ![k 0, k 1] (k i)) := by
  have hArrow (A : SoftMarkArrow) (last : Bool) :
      FastTreeMoving (fun j k =>
        A.value c D j (a j) (softMarkPair cross last ![k 0, k 1] (k i))) := by
    have hZ : Measure.QuasiMeasurePreserving
        (fun k : Shell 4 => softMarkPair cross last ![k 0, k 1] (k i)) volume volume :=
      (softMark_pair_pull cross last).comp (softMark_slot_pull i hi)
    have hm := A.vertex.moving c (lateShear c).cut D ha A.x A.y A.d
      (softMark_reverse_pull hZ A.reverse)
    by_cases hA : A.adjoint
    · simpa only [SoftMarkArrow.value, ite_eq_left hA] using hm.star
    · simpa only [SoftMarkArrow.value, ite_eq_right hA] using hm
  exact (hArrow X false).mul (hArrow Y true)

/-- A common dilation pays one square-root factor for each marked vertex. -/
theorem softMark_scale (cross : Bool) (X Y : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ z : Shell 2 × Space3 ∂volume,
      (a : ℂ) * softMarkProduct cross X Y c D j 1 (a • z.1) (a • z.2) =
        softMarkProduct cross X Y c D j a z.1 z.2 := by
  have hArrow (A : SoftMarkArrow) (last : Bool) :
      ∀ᵐ z : Shell 2 × Space3 ∂volume,
        (Real.sqrt a : ℂ) * A.value c D j 1 (softMarkPair cross last (a • z.1) (a • z.2)) =
          A.value c D j a (softMarkPair cross last z.1 z.2) := by
    filter_upwards [(softMark_reverse_pull (softMark_pair_pull cross last) A.reverse).ae
      planeTriple_ne_zero_ae] with z hz
    have hPair : softMarkPair cross last (a • z.1) (a • z.2) =
        a • softMarkPair cross last z.1 z.2 :=
      (softMarkPairLinear cross last).map_smul a z
    let p := softMarkPair cross last z.1 z.2
    have hp : (if A.reverse then (a • p).swap else a • p) =
        a • (if A.reverse then p.swap else p) := by
      cases A.reverse <;> rfl
    have hScale := A.vertex.scale c (lateShear c).cut D j ha A.x A.y A.d
      (if A.reverse then p.swap else p) hz
    rw [hPair]
    change (Real.sqrt a : ℂ) * A.value c D j 1 (a • p) = A.value c D j a p
    simp only [SoftMarkArrow.value, hp]
    split
    · simpa only [map_mul, Complex.conj_ofReal] using congrArg (starRingEnd ℂ) hScale
    · exact hScale
  filter_upwards [hArrow X false, hArrow Y true] with z hX hY
  have hs : (Real.sqrt a : ℂ)^2 = (a : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le]
  unfold softMarkProduct
  rw [← hX, ← hY, ← hs]
  ring

end QG.Scalar.Scattering
