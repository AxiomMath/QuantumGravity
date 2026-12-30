import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.PartitionOfUnity

/-! Glue local analytic families in the supremum norm on a compact cell. -/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Analytic continuous-map representatives on an open cover of a compact
metric space glue to a single analytic representative near the parameter. -/
theorem stationCellGlue {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MetricSpace X] [CompactSpace X] {p : P} {f : P → X → ℝ}
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ F : P → C(X, ℝ),
      AnalyticAt ℝ F p ∧ ∀ᶠ q in 𝓝 p, ∀ y ∈ U, F q y = f q y) :
    AnalyticAt ℝ (fun q => ContinuousMap.mkD (f q) 0) p := by
  classical
  choose U hOpen hMem F hAnalytic hAgree using h
  have hCover : (univ : Set X) ⊆ ⋃ i, U i :=
    fun x _ => mem_iUnion.mpr ⟨x, hMem x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  have hFiniteCover : (univ : Set X) ⊆ ⋃ i : ↥s, U i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : ↥s => U i) (fun i => hOpen i) hFiniteCover
  let G (q : P) : C(X, ℝ) := ∑ i : ↥s, ρ i * F i q
  have hG : AnalyticAt ℝ G p :=
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hAnalytic i)
  refine hG.congr ?_
  have hLocal : ∀ᶠ q in 𝓝 p, ∀ i : ↥s, ∀ x ∈ U i, F i q x = f q x :=
    eventually_all.2 (fun i => hAgree i)
  filter_upwards [hLocal] with q hq
  have hPoint (x : X) : G q x = f q x := by
    have hTotal : ∑ i : ↥s, ρ i x = 1 :=
      ρ.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
    calc
      G q x = ∑ i : ↥s, ρ i x * F i q x := by simp [G, ContinuousMap.sum_apply]
      _ = ∑ i : ↥s, ρ i x * f q x := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hxi : x ∈ U i
        · rw [hq i x hxi]
        · have hz : ρ i x = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hx => hxi (hρ i hx))
          rw [hz, zero_mul, zero_mul]
      _ = f q x := by rw [← Finset.sum_mul, hTotal, one_mul]
  have hContinuous : Continuous (f q) := (G q).continuous.congr hPoint
  exact ContinuousMap.ext fun x =>
    (hPoint x).trans (ContinuousMap.mkD_apply_of_continuous hContinuous).symm


end QG.Scalar.Measurements.Stations
