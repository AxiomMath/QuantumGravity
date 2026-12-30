import QG.Geometry.Constraints.Energy
import QG.Geometry.Constraints.Leading

/-! The nonlinear factors vanish individually at the flat end. Polarizing
their product leaves one first variation per factor and counts every
permutation, including multiplicities of repeated directions. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {c : Constants} {C : Chart c} {j k : ℕ}

theorem flat_gamma (C : Chart c) (a i j : Axis) :
    (fun x => gamma3 (metric c 0 (C.solve 0)) x a i j) = 0 := by
  funext x
  simp [gamma3, partialD]

theorem flat_ricci (C : Chart c) (i j : Axis) :
    (fun x => ricci3 (metric c 0 (C.solve 0)) x i j) = 0 := by
  funext x
  simp [ricci3, gamma3, partialD]

theorem base_zero (C : Chart c) (a : SourceTensor) :
    baseTensor C 0 a = 0 := by
  funext l x
  have hr (i j : Axis) : ricci3 (metric c 0 (C.solve 0)) x i j = 0 :=
    congrFun (flat_ricci C i j) x
  cases a <;> rcases l with _ | ⟨i, _ | ⟨j, _ | l⟩⟩ <;>
    simp [baseTensor, hr, dot3, partialD]

theorem covariant_zero (h : Metric3) : covariant h 0 = 0 := by
  funext l x
  cases l <;> simp [covariant]

abbrev FactorArgs := Factor × List Axis

def atFactor (C : Chart c) (z : Label) (b : FactorArgs) : Function3 :=
  (covariant (metric c z (C.solve z)))^[b.1.derivatives] (baseTensor C z b.1.field) b.2

theorem atFactor_zero (C : Chart c) (b : FactorArgs) : atFactor C 0 b = 0 := by
  rw [atFactor, base_zero, Function.iterate_fixed (covariant_zero _) b.1.derivatives]
  rfl

def arguments : List Factor → List Axis → List FactorArgs
  | [], _ => []
  | b :: bs, l => (b, l.take b.rank) :: arguments bs (l.drop b.rank)

@[simp] theorem arguments_length (bs : List Factor) (l : List Axis) :
    (arguments bs l).length = bs.length := by
  induction bs generalizing l with
  | nil => rfl
  | cons _ _ ih => simp [arguments, ih]

theorem tensorProduct_arguments (C : Chart c) (z : Label) (x : Space3)
    (bs : List Factor) (l : List Axis) :
    tensorProductAt C z x bs l = ((arguments bs l).map fun b => atFactor C z b x).prod := by
  induction bs generalizing l with
  | nil => rfl
  | cons _ _ ih => simp only [arguments, tensorProductAt, List.map_cons, List.prod_cons, ih]; rfl

abbrev Assignment (ν : Contraction j) := Fin (slots ν.factors) → Axis

def factorAt (ν : Contraction j) (a : Assignment ν) (i : Fin j) : FactorArgs :=
  (arguments ν.factors (List.ofFn a)).get
    (i.cast (by rw [arguments_length, ν.arity]))

theorem tensorProduct_eq (ν : Contraction j) (a : Assignment ν)
    (C : Chart c) (z : Label) (x : Space3) :
    tensorProductAt C z x ν.factors (List.ofFn a) =
      ∏ i, atFactor C z (factorAt ν a i) x := by
  have he : List.ofFn (factorAt ν a) = arguments ν.factors (List.ofFn a) := by
    let l := arguments ν.factors (List.ofFn a)
    have hl : l.length = j := (arguments_length ..).trans ν.arity
    exact (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
  rw [tensorProduct_arguments, ← he, List.map_ofFn, List.prod_ofFn]
  rfl

def pairWeight (ν : Contraction j) (a : Assignment ν) (M : Mat3) : ℝ :=
  ∏ i, if i < ν.pair i then M (a i) (a (ν.pair i)) else 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E →ₗ[ℝ] Label}

/-- Ordered multilinear term before symmetrization. -/
def linearDensity (C : Chart c) (L : E →ₗ[ℝ] Label) (ν : Contraction j) (x : Space3) :
    E [×j]→L[ℝ] ℝ :=
  ∑ a : Assignment ν, pairWeight ν a 1 •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compContinuousLinearMap
      (fun i => fderiv ℝ (fun y => atFactor C (L y) (factorAt ν a i) x) 0)

theorem linearDensity_apply (C : Chart c) (L : E →ₗ[ℝ] Label)
    (ν : Contraction j) (x : Space3) (v : Fin j → E) :
    linearDensity C L ν x v = ∑ a : Assignment ν, pairWeight ν a 1 *
      ∏ i, fderiv ℝ (fun y => atFactor C (L y) (factorAt ν a i) x) 0 (v i) := by
  simp only [linearDensity, sum_apply, smul_apply, smul_eq_mul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

namespace PlaneBounds

variable [FiniteDimensional ℝ E] (H : PlaneBounds C L)
include H

theorem factor_analytic (b : FactorArgs) (x : Space3) :
    AnalyticAt ℝ (fun y => atFactor C (L y) b x) 0 :=
  (H.factor b.1.field b.1.derivatives 0 b.2).bound.eval x

theorem pairing_analytic (ν : Contraction j) (a : Assignment ν) (x : Space3) :
    AnalyticAt ℝ (fun y =>
      pairWeight ν a (metric c (L y) (C.solve (L y)) x)⁻¹) 0 := by
  unfold pairWeight
  apply Finset.analyticAt_fun_prod
  intro i _
  by_cases h : i < ν.pair i
  · simp only [ite_eq_left h]
    exact (H.inverse 0 _ _).bound.eval x
  · simp only [ite_eq_right h]
    exact analyticAt_const

set_option maxHeartbeats 600000 in
theorem leading (ν : Contraction j) (x : Space3) (z : E) :
    Leading j (fun t : ℝ => ν.density C (L (t • z)) x)
      (linearDensity C L ν x (fun _ => z)) := by
  have hf (b : FactorArgs) : Leading 1 (fun t : ℝ => atFactor C (L (t • z)) b x)
      (fderiv ℝ (fun y => atFactor C (L y) b x) 0 z) := by
    rw [← ray_deriv (H.factor_analytic b x)]
    exact Leading.linear_term (analytic_ray (H.factor_analytic b x) z) (by simp [atFactor_zero])
  have ht (a : Assignment ν) :
      Leading j (fun t : ℝ => tensorProductAt C (L (t • z)) x ν.factors (List.ofFn a))
        (∏ i, fderiv ℝ (fun y => atFactor C (L y) (factorAt ν a i) x) 0 z) := by
    simp_rw [tensorProduct_eq]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Leading.prod Finset.univ (fun i _ => hf (factorAt ν a i))
  have hp (a : Assignment ν) := (Leading.constant_term
    (analytic_ray (H.pairing_analytic ν a x) z)).mul (ht a)
  have hv := Leading.constant_term (analytic_ray ((H.volume_form 0).bound.eval x) z)
  have hb := hv.mul (Leading.sum Finset.univ (fun a _ => hp a))
  simp only [Nat.zero_add, zero_smul, map_zero, flat_metric, inv_one, Matrix.det_one,
    Real.sqrt_one, one_mul] at hb
  rw [linearDensity_apply]
  unfold Contraction.density
  simp only [mul_comm (tensorProductAt ..)]
  exact hb

theorem vanishes (ν : Contraction j) (hj : 2 ≤ j) (hk : k < j) :
    iteratedFDeriv ℝ k (fun y => ∫ x, ν.density C (L y) x) 0 = 0 := by
  ext v
  rw [(H.mixed ν hj v).2]
  have he (x : Space3) : variation (fun y => ν.density C (L y)) v x = 0 := by
    rw [variation, mixed_zero ((H.density ν 0).bound.eval x)
      (fun z => (H.leading ν x z).below k hk)]
    rfl
  simp [he]

theorem polarized (ν : Contraction j) (hj : 2 ≤ j) (v : Fin j → E) :
    iteratedFDeriv ℝ j (fun y => ∫ x, ν.density C (L y) x) 0 v =
      ∫ x, ∑ σ : Equiv.Perm (Fin j), linearDensity C L ν x (fun i => v (σ i)) := by
  rw [(H.mixed ν hj v).2]
  exact integral_congr_ae (.of_forall fun x => polarize ((H.density ν 0).bound.eval x)
    _ (fun z => (H.leading ν x z).at_degree) v)

end PlaneBounds
end QG.Geometry
