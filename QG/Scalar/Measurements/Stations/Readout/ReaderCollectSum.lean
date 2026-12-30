import QG.ScalarModel.Processes
import QG.Witness.Dilation
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Finite collection of the physical branches of a complete measurement. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness

set_option autoImplicit false

variable {H K : Hilbert} {ι : Type} [Fintype ι]
variable (A : ι → Op H) (D : ι → Channel H K)

private def branchKraus (i : ι) : Kraus (D i).toOperation :=
  Classical.choice (hasKraus (D i).toOperation)

private def collectKraus (p : Σ i, (branchKraus D i).index) : Between H K :=
  ((branchKraus D p.1).V p.2).comp (A p.1)

private theorem collectKraus_summable (v : H.E) :
    Summable (fun p => ‖collectKraus A D p v‖ ^ 2) :=
  (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun i => (branchKraus D i).sum (A i v), (hasSum_fintype _).summable⟩

private theorem collectKraus_bound (complete : (∑ i, (A i).adjoint * A i) = 1) (v : H.E) :
    (∑' p, ‖collectKraus A D p v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  have hs := congrArg (fun B : Op H => ⟪v, B v⟫_ℂ) complete
  simp only [sum_apply, inner_sum, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum] at hs
  rw [(collectKraus_summable A D v).tsum_sigma' (fun i => (branchKraus D i).sum (A i v)),
    tsum_fintype]
  exact (Finset.sum_le_sum fun i _ => (branchKraus D i).bound (A i v)).trans_eq
    (Complex.ofReal_injective hs)

private def collectOperation (complete : (∑ i, (A i).adjoint * A i) = 1) : Operation H K :=
  let V := collectKraus A D
  let hs := collectKraus_summable A D
  let hb := collectKraus_bound A D complete
  dilation (stack V hs hb) (stackBound V hs hb)

private theorem collectOperation_pull (complete : (∑ i, (A i).adjoint * A i) = 1)
    (B : Op K) : (collectOperation A D complete).pull B =
      ∑ i, oneKraus (A i) ((D i).pull B) := by
  apply operatorDiag
  intro v
  let V := stack (collectKraus A D) (collectKraus_summable A D) (collectKraus_bound A D complete)
  change ⟪v, dilatedPull V B v⟫_ℂ = _
  have hsum (i : ι) := (branchKraus D i).reading B (A i v)
  have hall : Summable (fun p => ⟪collectKraus A D p v, B (collectKraus A D p v)⟫_ℂ) :=
    Summable.of_norm_bounded ((collectKraus_summable A D v).mul_left ‖B‖)
      (fun p => diagonalBound le_rfl (collectKraus A D p v))
  rw [← (dilatedPair V B v v).tsum_eq]
  change (∑' p, ⟪collectKraus A D p v, B (collectKraus A D p v)⟫_ℂ) = _
  rw [hall.tsum_sigma' (fun i => (hsum i).summable), tsum_fintype, sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (hsum i).tsum_eq.trans (sandwichEntry (A i) ((D i).pull B) v v).symm

/-- First apply the record's single Kraus operator, then its conditional
channel. Completeness of those Kraus operators makes the sum unital. -/
def collectBranchChannel (complete : (∑ i, (A i).adjoint * A i) = 1) : Channel H K where
  toOperation := collectOperation A D complete
  total := by
    rw [collectOperation_pull, ← complete]
    apply Finset.sum_congr rfl
    intro i _
    rw [(D i).total]
    rfl

theorem collectBranchChannel_pull (complete : (∑ i, (A i).adjoint * A i) = 1)
    (B : Op K) : (collectBranchChannel A D complete).pull B =
      ∑ i, oneKraus (A i) ((D i).pull B) :=
  collectOperation_pull A D complete B

end QG.Scalar.Measurements.Stations
