import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasQuantitativeCutoff
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.Pi

/-! A product mollifier with dimension-dependent Lebesgue derivative prices. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option maxHeartbeats 1200000

private theorem scheduledProductKernel_eq_zero {ι : Type*} [Fintype ι]
    (g : ι → ℂ → ℝ) (hg : ∀ i z, z ∉ closedBall (0 : ℂ) 1 → g i z = 0)
    (x : ι → ℂ) (hx : x ∉ closedBall 0 1) :
    (∏ i, g i (x i)) = 0 := by
  simp only [mem_closedBall_zero_iff] at hx
  rw [pi_norm_le_iff_of_nonneg zero_le_one] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hg i (x i)
    (by simpa only [mem_closedBall_zero_iff] using (not_le.mpr hi)))

private theorem scheduledProductKernel_support {ι : Type*} [Fintype ι]
    (g : ι → ℂ → ℝ) (hg : ∀ i z, z ∉ closedBall (0 : ℂ) 1 → g i z = 0) :
    tsupport (fun x : ι → ℂ => ∏ i, g i (x i)) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  exact not_not.mp (fun h => hx (scheduledProductKernel_eq_zero g hg x h))

/-- For the coefficient sup norm, the product of a single complex
coordinate kernel has normalized mass one and its order-`n` Lebesgue
derivative norm grows at most as rank to the power `n`. The underlying
coordinate kernel has fixed real dimension two. -/
theorem regularHeatScheduledTube_product_mollifier_through {ι : Type*} [Fintype ι]
    (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ z, 0 ≤ f z)
    (hfS : tsupport f ⊆ closedBall 0 1) (hfInt : ∫ z, f z = 1)
    {B : ℝ} {k : ℕ}
    (hfD : ∀ n ≤ k, (∫ z, ‖iteratedFDeriv ℝ n f z‖) ≤ B ^ n) :
    let G (x : ι → ℂ) := ∏ i, f (x i)
    ContDiff ℝ ∞ G ∧ (∀ x, 0 ≤ G x) ∧ tsupport G ⊆ closedBall 0 1 ∧ (∫ x, G x) = 1 ∧
      ∀ n ≤ k, (∫ x, ‖iteratedFDeriv ℝ n G x‖) ≤ ((Fintype.card ι : ℝ) * B) ^ n := by
  classical
  intro G
  let P (i : ι) : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hP (i : ι) : ‖P i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i
  have hSmooth : ContDiff ℝ ∞ G :=
    contDiff_prod (fun i _ => hf.comp (P i).contDiff)
  have hS : tsupport G ⊆ closedBall 0 1 := by
    apply scheduledProductKernel_support
    exact fun i z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hfS h))
  have hInt : ∫ x, G x = 1 := by
    change ∫ x : ι → ℂ, ∏ i, f (x i) = _
    rw [integral_fintype_prod_volume_eq_pow, hfInt, one_pow]
  refine ⟨hSmooth, fun x => Finset.prod_nonneg fun i _ => hf₀ (x i), hS, hInt, fun n hn => ?_⟩
  let A (p : Sym ι n) (x : ι → ℂ) :=
    ∏ i, ‖iteratedFDeriv ℝ ((p : Multiset ι).count i) f (x i)‖
  let U := (Finset.univ : Finset ι).sym n
  have hIA (p : Sym ι n) : Integrable (A p) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_finsetProd _ fun i _ =>
        (hf.continuous_iteratedFDeriv (by simp)).norm.comp (continuous_apply i)
    · apply (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset isClosed_closure
      refine scheduledProductKernel_support (fun i z => ‖iteratedFDeriv ℝ ((p : Multiset ι).count i) f z‖) ?_
      intro i z hz
      have hs : z ∉ tsupport (iteratedFDeriv ℝ ((p : Multiset ι).count i) f) :=
        fun h => hz (hfS (tsupport_iteratedFDeriv_subset _ h))
      rw [image_eq_zero_of_notMem_tsupport hs, norm_zero]
  have hFactor (i : ι) (m : ℕ) (x : ι → ℂ) :
      ‖iteratedFDeriv ℝ m (f ∘ P i) x‖ ≤ ‖iteratedFDeriv ℝ m f (x i)‖ := by
    rw [(P i).iteratedFDeriv_comp_right hf x (by simp)]
    refine ((iteratedFDeriv ℝ m f (P i x)).norm_compContinuousLinearMap_le fun _ => P i).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hP i))
  have hMajor (x : ι → ℂ) :
      ‖iteratedFDeriv ℝ n G x‖ ≤ ∑ p ∈ U, ((p : Multiset ι).countPerms : ℝ) * A p x := by
    refine (norm_iteratedFDeriv_prod_le (u := Finset.univ) (f := fun i => f ∘ P i)
      (fun i _ => hf.comp (P i).contDiff) (x := x) (n := n) (by simp)).trans ?_
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hFactor i _ x)) (Nat.cast_nonneg _)
  have hSumInt : Integrable (fun x => ∑ p ∈ U, ((p : Multiset ι).countPerms : ℝ) * A p x) :=
    integrable_finsetSum _ fun p _ => (hIA p).const_mul _
  have hMass (p : Sym ι n) (hp : p ∈ U) : (∫ x, A p x) ≤ B ^ n := by
    unfold A
    rw [integral_fintype_prod_volume_eq_prod (fun i (z : ℂ) => ‖iteratedFDeriv ℝ ((p : Multiset ι).count i) f z‖)]
    calc
      _ ≤ ∏ i, B ^ ((p : Multiset ι).count i) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => norm_nonneg _)
          (fun i _ => hfD _ ((Multiset.count_le_card _ _).trans (p.property.le.trans hn)))
      _ = B ^ n := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.sum_count_of_mem_sym hp]
  have hPerm : (∑ p ∈ U, ((p : Multiset ι).countPerms : ℝ)) = (Fintype.card ι : ℝ) ^ n := by
    simpa [U] using ((Finset.univ : Finset ι).sum_pow (fun _ => (1 : ℝ)) n).symm
  calc
    _ ≤ ∫ x, ∑ p ∈ U, ((p : Multiset ι).countPerms : ℝ) * A p x :=
      integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hSumInt (.of_forall hMajor)
    _ = ∑ p ∈ U, ((p : Multiset ι).countPerms : ℝ) * (∫ x, A p x) := by
      rw [integral_finsetSum _ (fun p _ => (hIA p).const_mul _)]
      simp only [integral_const_mul]
    _ ≤ ∑ p ∈ U, ((p : Multiset ι).countPerms : ℝ) * B ^ n :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hMass p hp) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hPerm, mul_pow]

/-- The fourth-order specialization used by the energy compression. -/
theorem regularHeatScheduledTube_product_mollifier {ι : Type*} [Fintype ι]
    (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ z, 0 ≤ f z)
    (hfS : tsupport f ⊆ closedBall 0 1) (hfInt : ∫ z, f z = 1)
    {B : ℝ}
    (hfD : ∀ n ≤ 4, (∫ z, ‖iteratedFDeriv ℝ n f z‖) ≤ B ^ n) :
    let G (x : ι → ℂ) := ∏ i, f (x i)
    ContDiff ℝ ∞ G ∧ (∀ x, 0 ≤ G x) ∧ tsupport G ⊆ closedBall 0 1 ∧ (∫ x, G x) = 1 ∧
      ∀ n ≤ 4, (∫ x, ‖iteratedFDeriv ℝ n G x‖) ≤ ((Fintype.card ι : ℝ) * B) ^ n :=
  regularHeatScheduledTube_product_mollifier_through f hf hf₀ hfS hfInt hfD

end QG.Scalar.Fields
