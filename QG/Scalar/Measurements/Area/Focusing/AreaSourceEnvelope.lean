import QG.Scalar.Measurements.Area.Modular.AreaInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A summable pointwise radial envelope from the frozen smooth profile norm. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Classical ContDiff ENNReal Topology

namespace QG.Scalar.Laboratory

private theorem source_iteratedDeriv_support {f : ℝ → ℝ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => rw [iteratedDeriv_zero]
  | succ n hn => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans hn

private theorem source_iteratedDeriv_sq_integrable {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (j : ModeIndex) (n : ℕ) :
    Integrable (fun r => (iteratedDeriv n (Y j) r)^2) := by
  obtain ⟨K, hK, _, hSupp⟩ := hY.1
  have hC : HasCompactSupport (iteratedDeriv n (Y j)) :=
    hK.of_isClosed_subset isClosed_closure ((source_iteratedDeriv_support n).trans (hSupp j))
  apply ((hY.2.1 j n).continuous_iteratedDeriv n le_rfl).pow 2 |>.integrable_of_hasCompactSupport
  simpa only [pow_two] using hC.mul_right (f' := iteratedDeriv n (Y j))

private def sourceRadialBudget (Y : Profile) (j : ModeIndex) : ℝ :=
  ∑ n ∈ Finset.range 5, ∫ r, (iteratedDeriv n (Y j) r)^2

private theorem sourceRadialBudget_nonneg (Y : Profile) (j : ModeIndex) :
    0 ≤ sourceRadialBudget Y j :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem sourceRadialBudget_summable {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (m : ℕ) :
    Summable (fun j => ((j.degree : ℝ) + 1)^m * sourceRadialBudget Y j) := by
  let W (j : ModeIndex) := ((j.degree : ℝ) + 1)^m
  have hSum (n : ℕ) : Summable (fun j => W j * (∫ r, (iteratedDeriv n (Y j) r)^2)) := by
    apply (ENNReal.summable_toReal (hY.2.2 n m).ne).congr
    intro j
    have hW : 0 ≤ W j := by dsimp [W]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal ((source_iteratedDeriv_sq_integrable hY j n).const_mul (W j))
      (ae_of_all _ fun _ => mul_nonneg hW (sq_nonneg _)),
      integral_const_mul, ENNReal.toReal_ofReal (mul_nonneg hW (integral_nonneg fun _ => sq_nonneg _))]
  simpa only [sourceRadialBudget, Finset.mul_sum, Finset.sum_apply, W] using
    (summable_sum (s := Finset.range 5) fun n _ => hSum n)

private theorem source_iteratedDeriv_sq_le {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (j : ModeIndex) {n : ℕ} (hn : n ≤ 3) (t : ℝ) :
    (iteratedDeriv n (Y j) t)^2 ≤ sourceRadialBudget Y j := by
  let f := iteratedDeriv n (Y j)
  let fp := iteratedDeriv (n + 1) (Y j)
  obtain ⟨K, _, hIn, hSupp⟩ := hY.1
  have hK : tsupport f ⊆ I.range := (source_iteratedDeriv_support n).trans ((hSupp j).trans hIn)
  have hZ : f I.A = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => lt_irrefl _ (hK h).1)
  by_cases ht : I.A ≤ t
  · have hf : Differentiable ℝ f :=
      (hY.2.1 j (n + 1)).differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)
    have hFp : Continuous fp := (hY.2.1 j (n + 1)).continuous_iteratedDeriv (n + 1) le_rfl
    have hDer (x : ℝ) : HasDerivAt (fun r => (f r)^2) (2 * f x * fp x) x := by
      have h : HasDerivAt f (fp x) x := by
        simpa only [fp, iteratedDeriv_succ, f] using (hf x).hasDerivAt
      convert h.pow 2 using 1
      ring
    have hC : Continuous (fun r => 2 * f r * fp r) :=
      (continuous_const.mul hf.continuous).mul hFp
    have hEq : (∫ r in I.A..t, 2 * f r * fp r) = (f t)^2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hDer r)
        (hC.intervalIntegrable _ _), hZ, zero_pow (by decide), sub_zero]
    have hLe : (∫ r in I.A..t, 2 * f r * fp r) ≤
        ∫ r in I.A..t, (f r)^2 + (fp r)^2 :=
      intervalIntegral.integral_mono_on ht (hC.intervalIntegrable _ _)
        (((hf.continuous.pow 2).add (hFp.pow 2)).intervalIntegrable _ _)
        (fun r _ => by nlinarith [sq_nonneg (f r - fp r)])
    have hFull : (∫ r in I.A..t, (f r)^2 + (fp r)^2) ≤ ∫ r, (f r)^2 + (fp r)^2 := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_le_integral ((source_iteratedDeriv_sq_integrable hY j n).add
        (source_iteratedDeriv_sq_integrable hY j (n+1)))
        (ae_of_all _ fun r => add_nonneg (sq_nonneg (f r)) (sq_nonneg (fp r)))
    rw [integral_add (source_iteratedDeriv_sq_integrable hY j n)
      (source_iteratedDeriv_sq_integrable hY j (n+1))] at hFull
    have hsum : (∫ r, (f r)^2) + (∫ r, (fp r)^2) ≤ sourceRadialBudget Y j := by
      have hSub : ({n, n + 1} : Finset ℕ) ⊆ Finset.range 5 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
        rcases hi with rfl | rfl <;> omega
      simpa only [f, fp, sourceRadialBudget, Finset.sum_insert (by simp : n ∉ ({n+1} : Finset ℕ)), Finset.sum_singleton]
        using (Finset.sum_le_sum_of_subset_of_nonneg hSub
          (f := fun n => ∫ r, (iteratedDeriv n (Y j) r)^2)
          (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _))
    change (f t)^2 ≤ _
    exact hEq ▸ hLe.trans (hFull.trans hsum)
  · have hz : f t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hK h).1.le)
    change (f t)^2 ≤ _
    rw [hz, zero_pow (by decide)]
    exact sourceRadialBudget_nonneg Y j

private theorem source_iteratedDeriv_norm_le {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (j : ModeIndex) {n : ℕ} (hn : n ≤ 3) (t : ℝ) :
    ‖iteratedDeriv n (Y j) t‖ ≤ Real.sqrt (sourceRadialBudget Y j) := by
  rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (sourceRadialBudget_nonneg Y j), sq_abs]
  exact source_iteratedDeriv_sq_le hY j hn t


end QG.Scalar.Laboratory
