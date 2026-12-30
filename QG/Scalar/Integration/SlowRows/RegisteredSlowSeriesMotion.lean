import QG.Scalar.Integration.Splitting.RegisteredRowMotion

/-! Self-adjointness and signed motion of the norm-convergent slow series. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open Scattering.RadialRegistration (base)
open private signed_sum_motion from QG.Scalar.Integration.Splitting.RegisteredRowMotion

set_option autoImplicit false

/-- A norm-convergent sum of self-adjoint slow shells is self-adjoint. -/
theorem slow_sum_self {T : ℕ → Op completedHilbert} {R : Op completedHilbert}
    (h : HasSum T R) (hs : ∀ i, IsSelfAdjoint (T i)) : IsSelfAdjoint R := by
  change star R = R
  exact tendsto_nhds_unique_of_forall ((continuous_star.tendsto R).comp h.tendsto_sum_nat)
    h.tendsto_sum_nat fun n => (isSelfAdjoint_sum (Finset.range n) fun i _ => hs i).star_eq

/-- Signed motion survives the operator-norm limit of the finite shell sums. -/
theorem slow_sum_motion (c : Constants) (M : RadialMotion) {T : ℕ → Op completedHilbert}
    {R : Op completedHilbert} (h : HasSum T R)
    (hs : ∀ i, Function.Commute (Complex.I • T i : Op completedHilbert) (M.act (base c))) :
    Function.Commute (Complex.I • R : Op completedHilbert) (M.act (base c)) := by
  intro v
  have hEval (w : completedHilbert.E) :
      Tendsto (fun n => (Complex.I • ∑ i ∈ Finset.range n, T i : Op completedHilbert) w)
        atTop (𝓝 ((Complex.I • R : Op completedHilbert) w)) :=
    ((ContinuousLinearMap.apply ℂ completedHilbert.E w).continuous.tendsto _).comp
      (h.tendsto_sum_nat.const_smul Complex.I)
  exact tendsto_nhds_unique_of_forall (hEval (M.act (base c) v))
    (((M.continuous_act (base c)).tendsto _).comp (hEval v))
    fun n => signed_sum_motion M (Finset.range n) T (fun i _ => hs i) v

/-- A commuting compression preserves the signed motion of the middle operator. -/
theorem slow_compression_motion (c : Constants) (M : RadialMotion) {X F : Op completedHilbert}
    (hX : Function.Commute X (M.act (base c)))
    (hF : Function.Commute (Complex.I • F : Op completedHilbert) (M.act (base c))) :
    Function.Commute (Complex.I • (X * F * X) : Op completedHilbert) (M.act (base c)) := by
  rw [show Complex.I • (X * F * X) = X * (Complex.I • F) * X by
    rw [mul_smul_comm, smul_mul_assoc]]
  exact (hX.comp_left hF).comp_left hX


end QG.Scalar.Integration.RegisteredSplitting
