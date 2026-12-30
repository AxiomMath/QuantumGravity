import QG.Scalar.Fields.Peierls.WaitLegendreCarrier
import QG.Scalar.Fields.Peierls.WaitCausalHomogeneous

/-! A common late boundary for all homogeneous tests of one complete source. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Geometry.Hamiltonian (pairing)

theorem movePoints_zero (g : Metric4) (φ : Function4) (u : Source) :
    Null.movePoints g φ u 0 = u := by
  have hAt (k : Index) : at4 (0 : Four) k = 0 := by
    refine Fin.cases ?_ (fun j => ?_) k <;> rfl
  apply Prod.ext
  · funext q
    ext j k
    simp [Null.movePoints,Null.lie,d4,hAt]
  · funext q
    simp [Null.movePoints]

/-- A compact source on a nonempty signed wait has a future interior
date at which its complete spacetime pairing is the negative Legendre
boundary form for every smooth homogeneous test. The uncorrected causal
difference has all four slots in spatial Lebesgue L² at that same date. -/
theorem wait_causalDifferenceLegendre_lateSlice {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length) (hI : (interior d i).Nonempty)
    {J r a : Source}
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false)
    (hrCarry : WaitSpatialCarrier d i r) (haCarry : WaitSpatialCarrier d i a) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    ∃ t ∈ interior d i,
      (∀ p ∈ locus J, p.1 < t) ∧
      CanonicalDirectionL2 (fun y => boundaryLegendreDirection c g φ (r - a) (t,y)) ∧
      ∀ u : Source,
        (∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' interior d i) ∧
          ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' interior d i)) →
        (∀ p : Four, p.1 ∈ interior d i → (u.1 p).IsSymm ∧
          HasDerivAt (fun z : ℝ => fieldEq c (g + z • u.1) (φ + z • u.2) p) 0 0) →
        sourcePair g J u =
          -(∫ y, pairing (boundaryLegendreDirection c g φ u (t,y))
            (boundaryLegendreDirection c g φ (r - a) (t,y))) := by
  dsimp only
  obtain ⟨E⟩ := exists_waitSlabExhaustion_of_completeSource hI hJ
  have hspan : Icc E.before E.after ⊆ interior d i :=
    (Icc_subset_Icc (E.lo_before 0).le (E.after_hi 0).le).trans (E.inside 0)
  have ht : E.after ∈ interior d i := hspan ⟨E.ordered.le, le_rfl⟩
  have hJ' : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (Ioo E.before E.after) J :=
    ⟨hJ.1, hJ.2.1, hJ.2.2.1, E.source_dates,
      fun p hp => hJ.2.2.2.2 p (hspan (Ioo_subset_Icc_self hp))⟩
  refine ⟨E.after, ht, fun p hp => (E.source_dates (mem_image_of_mem Prod.fst hp)).2,
    wait_causalDifferenceLegendre_memLp e hd hi hr ha hrCarry haCarry ht, ?_⟩
  intro u hu hEq
  exact wait_causalDifferenceLegendre_after e hd hi E.ordered.le hspan hJ' hu hEq hr ha hrCarry haCarry

/-- The two independently selected causal differences have a common late
slice on which their full Legendre skew form is the Peierls bracket.
Both causal differences have all four spatial slots in Lebesgue L². -/
theorem wait_causalDifferenceLegendre_latePair {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length) (hI : (interior d i).Nonempty)
    {J K r a R A : Source}
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    (hK : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) K)
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false)
    (hR : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) K R true)
    (hA : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) K A false)
    (hrCarry : WaitSpatialCarrier d i r) (haCarry : WaitSpatialCarrier d i a)
    (hRCarry : WaitSpatialCarrier d i R) (hACarry : WaitSpatialCarrier d i A) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    ∃ t ∈ interior d i, (∀ p ∈ locus J ∪ locus K, p.1 < t) ∧
      (let u := fun y => boundaryLegendreDirection c g φ (r - a) (t,y)
       let v := fun y => boundaryLegendreDirection c g φ (R - A) (t,y)
       CanonicalDirectionL2 u ∧ CanonicalDirectionL2 v ∧
       sourcePair g J (R - A) = fullCanonicalForm u v ∧
       ∀ b : Source,
         (∀ n : ℕ, ContDiffOn ℝ n b.1 (Prod.fst ⁻¹' interior d i) ∧
           ContDiffOn ℝ n b.2 (Prod.fst ⁻¹' interior d i)) →
         (∀ p : Four, p.1 ∈ interior d i → (b.1 p).IsSymm ∧
           HasDerivAt (fun s : ℝ => fieldEq c (g + s • b.1) (φ + s • b.2) p) 0 0) →
         let B := fun y => boundaryLegendreDirection c g φ b (t,y)
         sourcePair g J b = -fullCanonicalForm B u ∧
         sourcePair g K b = -fullCanonicalForm B v) := by
  dsimp only
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  have hL : Prod.fst '' (locus J ∪ locus K) ⊆ interior d i := by
    rw [image_union]
    exact union_subset hJ.2.2.2.1 hK.2.2.2.1
  obtain ⟨E⟩ := exists_waitSlabExhaustion hI
    ((completeSource_locus_compact hJ).union (completeSource_locus_compact hK)) hL
  have hspan : Icc E.before E.after ⊆ interior d i :=
    (Icc_subset_Icc (E.lo_before 0).le (E.after_hi 0).le).trans (E.inside 0)
  have ht := hspan ⟨E.ordered.le,le_rfl⟩
  have hJ' : CompleteSource g φ (Ioo E.before E.after) J :=
    ⟨hJ.1,hJ.2.1,hJ.2.2.1,fun _ h => E.source_dates (image_mono subset_union_left h),
      fun p hp => hJ.2.2.2.2 p (hspan (Ioo_subset_Icc_self hp))⟩
  have hK' : CompleteSource g φ (Ioo E.before E.after) K :=
    ⟨hK.1,hK.2.1,hK.2.2.1,fun _ h => E.source_dates (image_mono subset_union_right h),
      fun p hp => hK.2.2.2.2 p (hspan (Ioo_subset_Icc_self hp))⟩
  have hSmooth (n : ℕ) :
      ContDiffOn ℝ n (R - A).1 (Prod.fst ⁻¹' interior d i) ∧
      ContDiffOn ℝ n (R - A).2 (Prod.fst ⁻¹' interior d i) :=
    ⟨(hR.1 n).1.sub (hA.1 n).1,(hR.1 n).2.sub (hA.1 n).2⟩
  have hEuler (p : Four) (hp : p.1 ∈ interior d i) : ((R - A).1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (g + s • (R - A).1) (φ + s • (R - A).2) p) 0 0 := by
    refine ⟨(hR.2 p hp).1.sub (hA.2 p hp).1,?_⟩
    have hh := wait_causalDifference_movePoints_homogeneous e hd hi hR hA
      (X := (0 : Four → Four)) contDiffOn_const p hp
    change HasDerivAt (fun s : ℝ => fieldEq c
      (g + s • (Null.movePoints g φ (R - A) 0).1) (φ + s • (Null.movePoints g φ (R - A) 0).2) p) 0 0 at hh
    rwa [movePoints_zero] at hh
  refine ⟨E.after,ht,fun p hp => (E.source_dates (mem_image_of_mem Prod.fst hp)).2,
    wait_causalDifferenceLegendre_memLp e hd hi hr ha hrCarry haCarry ht,
    wait_causalDifferenceLegendre_memLp e hd hi hR hA hRCarry hACarry ht,?_,?_⟩
  · rw [wait_causalDifferenceLegendre_after e hd hi E.ordered.le hspan hJ' hSmooth hEuler hr ha hrCarry haCarry]
    exact (fullCanonicalForm_skew _ _).symm
  · intro b hb hEq
    exact ⟨wait_causalDifferenceLegendre_after e hd hi E.ordered.le hspan hJ' hb hEq hr ha hrCarry haCarry,
      wait_causalDifferenceLegendre_after e hd hi E.ordered.le hspan hK' hb hEq hR hA hRCarry hACarry⟩

end QG.Scalar.Fields
