import QG.Witness.ScalarDerivative

/-! The scalar derivatives define a positive kernel on one common
conull set. Use a countable dense family of complex coefficients
on every finite principal block. -/

noncomputable section
open Filter MeasureTheory TopologicalSpace
open scoped ComplexOrder ComplexConjugate Topology
namespace QG.Witness

variable {ι X : Type}

private def quad (s : Finset ι) (z : ι → ℂ) (C : Matrix ι ι ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s, conj (z i) * C i j * z j

private theorem quadPositive {C : Matrix ι ι ℂ} (hc : C.PosSemidef) (s : Finset ι)
    (z : ι → ℂ) : 0 ≤ quad s z C := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (hc.submatrix (fun i : ↥s => i.val))).2 fun i => z i.val
  simpa only [dotProduct,Matrix.mulVec,Pi.star_apply,starRingEnd_apply,Matrix.submatrix_apply,
    Finset.mul_sum, ← mul_assoc,← Finset.sum_coe_sort s,quad] using h

variable [MeasurableSpace X] {μ : Measure X} {Q : X → Matrix ι ι ℂ}

def matrixIntegral (μ : Measure X) (Q : X → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∫ x, Q x i j ∂μ

private theorem quadIntegral (hi : ∀ i j, Integrable (fun x => Q x i j) μ)
    (s : Finset ι) (z : ι → ℂ) :
    Integrable (fun x => quad s z (Q x)) μ ∧
    (∫ x, quad s z (Q x) ∂μ) = quad s z (matrixIntegral μ Q) := by
  have hh (i j : ι) := ((hi i j).const_mul (conj (z i))).mul_const (z j)
  unfold quad
  constructor
  · exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hh _ _
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hh _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun _ _ => hh i _]
  simp only [integral_mul_const, integral_const_mul, matrixIntegral,Matrix.of_apply]

theorem positiveIntegral (hi : ∀ i j, Integrable (fun x => Q x i j) μ)
    (hp : ∀ x, (Q x).PosSemidef) : (matrixIntegral μ Q).PosSemidef := by
  constructor
  · ext i j
    change conj (∫ x, Q x j i ∂μ) = ∫ x, Q x i j ∂μ
    rw [← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => (hp x).1.apply i j)
  intro f
  change 0 ≤ quad f.support f (matrixIntegral μ Q)
  rw [← (quadIntegral hi _ _).2]
  exact integral_nonneg fun x => quadPositive (hp x) _ _

theorem positiveMatrixDerivative [Countable ι] [IsFiniteMeasure μ]
    (hi : ∀ i j, Integrable (fun x => Q x i j) μ)
    (hp : ∀ D, MeasurableSet D → (matrixIntegral (μ.restrict D) Q).PosSemidef) :
    ∀ᵐ x ∂μ, (Q x).PosSemidef := by
  have herm (i j : ι) : (fun x => conj (Q x j i)) =ᵐ[μ] fun x => Q x i j := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (Complex.conjCLE.integrable_comp_iff.mpr (hi j i)) (hi i j) fun D hd _ => ?_
    rw [integral_conj]
    exact (hp D hd).1.apply i j
  have pos (s : Finset ι) (z : ι → ℂ) : ∀ᵐ x ∂μ, 0 ≤ quad s z (Q x) := by
    refine positiveDerivative (quadIntegral hi s z).1 fun D hd => ?_
    rw [(quadIntegral (μ := μ.restrict D) (fun i j => (hi i j).integrableOn) s z).2]
    exact quadPositive (hp D hd) s z
  have h1 : ∀ᵐ x ∂μ, ∀ i j, conj (Q x j i) = Q x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => herm i j
  have h2 : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∀ n, 0 ≤ quad s (denseSeq (ι → ℂ) n) (Q x) :=
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun n => pos s _
  filter_upwards [h1,h2] with x hx hx'
  constructor
  · ext i j
    exact hx i j
  intro f
  change 0 ≤ quad f.support f (Q x)
  refine (denseRange_denseSeq (ι → ℂ)).induction_on
    (p := fun z => 0 ≤ quad f.support z (Q x)) f ?_ (hx' f.support)
  apply isClosed_le continuous_const
  unfold quad
  fun_prop

/-- Total diagonal mass one follows from scalar uniqueness, even if
the countable system basis has no prescribed ordering. -/
theorem traceDerivative [Countable ι] [IsProbabilityMeasure μ] {g : ι → X → ℝ}
    (hi : ∀ i, Integrable (g i) μ) (hp : ∀ i, ∀ᵐ x ∂μ, 0 ≤ g i x)
    (ht : ∀ D, MeasurableSet D → HasSum (fun i => ∫ x in D, g i x ∂μ) (μ.real D)) :
    ∀ᵐ x ∂μ, HasSum (fun i => g i x) 1 := by
  have he (D : Set X) (hd : MeasurableSet D) :
      (∫ x in D, ∑' i, g i x ∂μ) = μ.real D := by
    have hs : Summable (fun i => ∫ x in D, ‖g i x‖ ∂μ) := by
      apply (ht D hd).summable.congr
      intro i
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (μ := μ) (hp i)] with x hx
      exact (Real.norm_of_nonneg hx).symm
    exact (hasSum_integral_of_summable_integral_norm
      (fun i => (hi i).integrableOn) hs).unique (ht D hd)
  have hint : Integrable (fun x => ∑' i, g i x) μ :=
    Integrable.of_integral_ne_zero (by simpa using
      (he _ MeasurableSet.univ).trans_ne (by simp))
  have heq : (fun x => ∑' i, g i x) =ᵐ[μ] (fun _ => (1 : ℝ)) := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hint (integrable_const _)
    intro D hd _
    exact (he D hd).trans setIntegral_one_eq_measureReal.symm
  filter_upwards [heq] with x hx
  have h : Summable (fun i => g i x) :=
    Classical.byContradiction fun h => one_ne_zero (hx.symm.trans (tsum_eq_zero_of_not_summable h))
  exact h.hasSum_iff.mpr hx

end QG.Witness
