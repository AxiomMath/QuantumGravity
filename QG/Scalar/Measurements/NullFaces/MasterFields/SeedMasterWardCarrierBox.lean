import QG.Scalar.Fields.Peierls.ScalarWaveVariation
import Mathlib.Algebra.Polynomial.Roots

/-! Exponential time weights for an exact scalar-wave carrier. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.Scalar.Fields (differentiableAt_d4)
open QG.Scalar.Geometry.Gauge (d4_mul)
open scoped ContDiff Matrix.Norms.Frobenius Topology Polynomial

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1700000

private def timeComponent (i : Index) : ℝ := if i = 0 then 1 else 0

private def expTime (w : ℝ) (p : Four) : ℝ := Real.exp (w * p.1)

private theorem expTime_smooth (w : ℝ) : ContDiff ℝ ∞ (expTime w) := by
  unfold expTime
  fun_prop

private theorem d4_expTime (w : ℝ) (i : Index) (p : Four) :
    d4 (expTime w) i p = expTime w p * (w * timeComponent i) := by
  let F := ContinuousLinearMap.fst ℝ ℝ Space3
  have hF : HasFDerivAt (fun q : Four => w * q.1) (w • F) p := F.hasFDerivAt.const_mul w
  have h := hF.exp.fderiv
  change fderiv ℝ (fun q : Four => Real.exp (w * q.1)) p (unit4 i) = _
  rw [h]
  change Real.exp (w * p.1) * (w * (unit4 i).1) = _
  have hUnit : (unit4 i).1 = timeComponent i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unit4, timeComponent]
    · simp [unit4, timeComponent]
  rw [hUnit]
  rfl

private theorem expTime_first {β : Function4} (hβ : ContDiff ℝ ∞ β) (w : ℝ) (i : Index) :
    d4 (fun q => β q * expTime w q) i =
      fun p => expTime w p * (d4 β i p + (w * timeComponent i) * β p) := by
  funext p
  rw [d4_mul (hβ.differentiable (by simp) p) ((expTime_smooth w).differentiable (by simp) p),
    d4_expTime]
  ring

private theorem expTime_second {β : Function4} (hβ : ContDiff ℝ ∞ β)
    (w : ℝ) (i j : Index) (p : Four) :
    d4 (d4 (fun q => β q * expTime w q) j) i p =
      expTime w p * (d4 (d4 β j) i p +
        w * (timeComponent i * d4 β j p + timeComponent j * d4 β i p) +
        w^2 * (timeComponent i * timeComponent j * β p)) := by
  have hβ₂ : ContDiffAt ℝ 2 β p := (hβ.of_le (by simp)).contDiffAt
  have hβd := hβ₂.differentiableAt two_ne_zero
  have hβ₁ := differentiableAt_d4 hβ₂ j
  let L (q : Four) := d4 β j q + (w * timeComponent j) * β q
  have hL : DifferentiableAt ℝ L p := hβ₁.add (hβd.const_mul _)
  have hd : d4 L i p = d4 (d4 β j) i p + (w * timeComponent j) * d4 β i p := by
    change fderiv ℝ (fun q => d4 β j q + (w * timeComponent j) * β q) p (unit4 i) = _
    rw [fderiv_fun_add hβ₁ (hβd.const_mul (w * timeComponent j)), fderiv_const_mul hβd]
    rfl
  rw [expTime_first hβ w j]
  change d4 (fun q => expTime w q * L q) i p = _
  rw [d4_mul ((expTime_smooth w).differentiable (by simp) p) hL, d4_expTime, hd]
  dsimp only [L]
  ring

private def boxTimePolynomial (g : Metric4) (β : Function4) (p : Four) : ℝ[X] :=
  ∑ i : Index, ∑ j : Index,
    (Polynomial.monomial 0 ((g p)⁻¹ i j *
      (d4 (d4 β j) i p - ∑ k, connection g p k i j * d4 β k p)) +
    Polynomial.monomial 1 ((g p)⁻¹ i j *
      (timeComponent i * d4 β j p + timeComponent j * d4 β i p -
        ∑ k, connection g p k i j * timeComponent k * β p)) +
    Polynomial.monomial 2 ((g p)⁻¹ i j * (timeComponent i * timeComponent j * β p)))

private theorem boxTimePolynomial_coeff_two (g : Metric4) (β : Function4) (p : Four) :
    (boxTimePolynomial g β p).coeff 2 = (g p)⁻¹ 0 0 * β p := by
  norm_num [boxTimePolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_add,
    Polynomial.coeff_monomial, Fin.sum_univ_four, timeComponent]

private theorem box_expTime {g : Metric4} {β : Function4}
    (hβ : ContDiff ℝ ∞ β) (w : ℝ) (p : Four) :
    box g (fun q => β q * expTime w q) p = expTime w p * (boxTimePolynomial g β p).eval w := by
  unfold box boxTimePolynomial
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_monomial,
    pow_zero, pow_one, mul_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hConn :
      (∑ k, connection g p k i j * d4 (fun q => β q * expTime w q) k p) =
        expTime w p * ((∑ k, connection g p k i j * d4 β k p) +
          w * ∑ k, connection g p k i j * timeComponent k * β p) := by
    simp only [expTime_first hβ, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [expTime_second hβ, hConn]
  ring

/-- If the time conormal is non-null on the support of a smooth cutoff, one
real exponential time weight makes the resulting scalar wave nonzero on
a dense subset of that support. -/
theorem seedMaster_wardCarrier_box {g : Metric4} {β : Function4} (hβ : ContDiff ℝ ∞ β)
    (hg : ∀ p ∈ Function.support β, (g p)⁻¹ 0 0 ≠ 0) :
    ∃ w : ℝ, tsupport β ⊆ tsupport (box g (fun q : Four => β q * Real.exp (w * q.1))) := by
  classical
  obtain ⟨Q, hQc, hQ⟩ := TopologicalSpace.exists_countable_dense Four
  let U := Function.support β
  let V := U ∩ Q
  have hU : IsOpen U := isOpen_ne_fun hβ.continuous continuous_const
  have hDense : U ⊆ closure V := hQ.open_subset_closure_inter hU
  have hpoly (q : Four) (hq : q ∈ V) : boxTimePolynomial g β q ≠ 0 := by
    intro hz
    have hc := congrArg (fun P : ℝ[X] => P.coeff 2) hz
    rw [boxTimePolynomial_coeff_two, Polynomial.coeff_zero] at hc
    exact (mul_ne_zero (hg q hq.1) hq.1) hc
  let A := ⋃ q ∈ V, {s : ℝ | (boxTimePolynomial g β q).IsRoot s}
  have hAc : A.Countable := (hQc.mono inter_subset_right).biUnion fun q hq =>
    (Polynomial.finite_setOfPred_isRoot (hpoly q hq)).countable
  have hA : A ≠ univ := fun h => not_countable_univ (h ▸ hAc)
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem A).mp hA
  refine ⟨w, closure_minimal (hDense.trans (closure_minimal ?_ isClosed_closure)) isClosed_closure⟩
  intro q hq
  apply subset_tsupport
  intro hz
  apply hw
  refine mem_iUnion₂.mpr ⟨q, hq, ?_⟩
  change box g (fun p => β p * expTime w p) q = 0 at hz
  rw [box_expTime hβ] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'

end QG.Scalar.Measurements.Stations
