import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.DenselyOrdered

/-! Comparison of two smooth extensions of the same projected gate quotient. -/

noncomputable section
open Filter Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V]

omit [NormedSpace ℝ E] in
/-- The strict interior of the two existing collars identifies the full
germ of the literal quotient, including directions transverse to the
projected label set. -/
theorem signedLocal_gateExtension_eventuallyEq {P : E → V} (hP : Continuous P)
    {U : Set E} {W : Set V} {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    {B Q : E → ℝ}
    (hMatch : ∀ w ∈ cthickening d U, P w ∈ cthickening a W → B w = Q w)
    {w : E} (hw : w ∈ U) (hp : P w ∈ W) :
    B =ᶠ[𝓝 w] Q := by
  have hU := isOpen_thickening.mem_nhds (self_subset_thickening hd U hw)
  have hW := hP.continuousAt.eventually
    (isOpen_thickening.mem_nhds (self_subset_thickening ha W hp))
  filter_upwards [hU, hW] with v hv hp'
  exact hMatch v (thickening_subset_cthickening _ _ hv) (thickening_subset_cthickening _ _ hp')

/-- All the derivatives of the smooth extension vanish also at equality
in the cutoff condition. Projected probe power is quadratic on real
amplitude lines. This prevents a separate Hessian term on the threshold. -/
theorem signedLocal_gateExtension_inactive_jet {A B : E → ℝ} (hA : Continuous A)
    (hQuad : ∀ (t : ℝ) v, A (t • v) = t ^ 2 * A v)
    {edge : ℝ} (he : 0 < edge) (hZero : ∀ v, A v ≤ edge → B v = 0)
    {k m : ℕ} (hB : ContDiff ℝ k B) (hm : m ≤ k)
    {w : E} (hw : A w ≤ edge) :
    iteratedFDeriv ℝ m B w = 0 := by
  have hInt (v : E) (hv : A v < edge) : iteratedFDeriv ℝ m B v = 0 := by
    have hGerm : B =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [hA.continuousAt (x := v).eventually_lt continuousAt_const hv] with u hu
      exact hZero u hu.le
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using (Filter.EventuallyEq.iteratedFDeriv ℝ hGerm m).eq_of_nhds
  let C := {v | iteratedFDeriv ℝ m B v = 0}
  have hClosed : IsClosed C :=
    isClosed_eq (hB.continuous_iteratedFDeriv (by exact_mod_cast hm)) continuous_const
  have hIncl : Ioo (0 : ℝ) 1 ⊆ (fun t : ℝ => t • w) ⁻¹' C := by
    intro t ht
    apply hInt
    rw [hQuad]
    calc
      _ ≤ t ^ 2 * edge := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ < 1 * edge := mul_lt_mul_of_pos_right (by nlinarith [ht.1, ht.2]) he
      _ = edge := one_mul _
  have hContinuous : Continuous (fun t : ℝ => t • w) := continuous_id.smul continuous_const
  have hOne : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) :=
    mem_closure_iff_nhdsWithin_neBot.mpr (right_nhdsWithin_Ioo_neBot zero_lt_one)
  have h := closure_minimal hIncl (hClosed.preimage hContinuous) hOne
  simpa only [mem_preimage, one_smul, C, mem_ofPred_eq] using h

end QG.Scalar.Fields
