import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Localization of compact continuous Lebesgue tests for a sequence of
continuous source functions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry

/-- Zero limits on tests in open neighborhoods of a compact test's support
give a zero limit on the test itself. -/
theorem tendsto_integral_mul_of_local_compact_cancellation
    {E : Type*} [MetricSpace E] [LocallyCompactSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {S : ℕ → E → ℝ} (hS : ∀ n, Continuous (S n)) {φ : E → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hloc : ∀ x ∈ tsupport φ, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ {ψ : E → ℝ}, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        Tendsto (fun n => ∫ y, S n y * ψ y ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, S n y * φ y ∂μ) atTop (𝓝 0) := by
  classical
  choose U hUo hUx hUl using fun x : tsupport φ => hloc x x.2
  have hcov : tsupport φ ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hUx ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hφc.elim_finite_subcover U hUo hcov
  let V (j : s) := U j.1
  have hVcov : tsupport φ ⊆ ⋃ j, V j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hji, hju⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j, hji⟩, hju⟩
  obtain ⟨w, hwsub, hwcp⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    hφc V (fun j => hUo j.1) (locallyFinite_of_finite _) hVcov
  have hSum (x : E) (hx : x ∈ tsupport φ) : ∑ j : s, w j x = 1 := by
    change (∑ j : s, w.toFun j x) = 1
    simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one' x hx
  let p (j : s) (x : E) := w j x * φ x
  have hpC (j : s) : Continuous (p j) := (w j).continuous.mul hφ
  have hpK (j : s) : HasCompactSupport (p j) := hφc.mul_left
  have hpV (j : s) : tsupport (p j) ⊆ V j :=
    (tsupport_mul_subset_left (f := (w j : E → ℝ)) (g := φ)).trans (hwsub j)
  have hP (j : s) : Tendsto (fun n => ∫ x, S n x * p j x ∂μ) atTop (𝓝 0) :=
    hUl j.1 (hpC j) (hpK j) (hpV j)
  have hlim := tendsto_finsetSum Finset.univ fun j _ => hP j
  rw [Finset.sum_const_zero] at hlim
  refine hlim.congr fun n => ?_
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    have hsand : (∑ j : s, S n x * p j x) = S n x * ((∑ j : s, w j x) * φ x) := by
      simp only [p, Finset.sum_mul, Finset.mul_sum]
    rw [hsand]
    by_cases hx : x ∈ tsupport φ
    · rw [hSum x hx, one_mul]
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · exact fun j _ => ((hS n).mul (hpC j)).integrable_of_hasCompactSupport (hpK j).mul_left

end QG.Scalar.Geometry
