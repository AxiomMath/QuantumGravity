import QG.Geometry.Constraints.ConstraintTangent

/-! The four flat tensor coefficients of Volume I and all ordered differentiated slots,
with no solved chart on the right side. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {c : Constants} {C : Chart c} {L : E →ₗ[ℝ] Label} {j : ℕ}

def flatBase (c : Constants) (z : Label) : SourceTensor → CovTensor
  | .ricci, [i,j] => fun x => -c.kappa * grad2 (z.1.1.val i j) x / 2
  | .curvature, [i,j] => fun x => c.gamma * z.2.1.val i j x / c.kappa
  | .velocity, [] => z.2.2
  | .gradient, [i] => partialD z.1.2 i
  | _, _ => 0

def flatDeriv (T : CovTensor) : CovTensor
  | [] => 0
  | i :: l => partialD (T l) i

def flatFactor (c : Constants) (z : Label) (b : FactorArgs) : Function3 :=
  flatDeriv^[b.1.derivatives] (flatBase c z b.1.field) b.2

theorem flat_ordered (T : CovTensor) (a l : List Axis) :
    flatDeriv^[a.length] T (a ++ l) = spatialDerivative (T l) a := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    simp only [List.length_cons, Function.iterate_succ_apply', List.cons_append, flatDeriv, ih]
    rfl

def flatDensity (c : Constants) (ν : Contraction j) (x : Space3) (v : Fin j → Label) : ℝ :=
  ∑ a : Assignment ν, pairWeight ν a 1 * ∏ i, flatFactor c (v i) (factorAt ν a i) x

theorem flatRicci_TT (c : Constants) (z : Label) {p : Potentials} (hp : p.u = 0)
    (i j : Axis) :
    flatRicci (metric c z p) i j = flatBase c z .ricci [i,j] := by
  have hu : ContDiff ℝ 2 p.u := by rw [hp]; exact contDiff_const
  have hd (a : Axis) : flatDiv (metric c z p) a = 0 := by
    rw [flatDiv_metric c z (hu.differentiable (by simp)), hp]
    simp
  have he (a : Axis) :
      partialD (fun y => metric c z p y i j) a =
        fun x => c.kappa * partialD (z.1.1.val i j) a x := by
    funext x
    rw [metric_partial c z p x (hu.differentiable (by simp) x), hp]
    simp
  funext x
  rw [flatRicci_formula (metric_smooth₂ c z hu) (metric_symmetric c z p)]
  simp only [hd, grad2, he, trace_metric, hp, flatBase, partialD_scale, ← Finset.mul_sum]
  have hc : partialD (fun _ => 1) i = 0 := by funext y; simp [partialD]
  simp [hc]

namespace PlaneBounds

variable (H : PlaneBounds C L) (z : E)
include H

theorem tangent_piTensor (i j : Axis) :
    Tangent z (fun y x => piTensor c (L y) (C.solve (L y)) x i j)
      (fun x => (L z).2.1.val i j x / c.kappa) := by
  have ht := H.tangent_momentum z i j
  simpa [piTensor, H.vector_first_zero z] using ht

theorem tangent_lower (i j : Axis) :
    Tangent z (fun y x => (metric c (L y) (C.solve (L y)) x *
        piTensor c (L y) (C.solve (L y)) x * metric c (L y) (C.solve (L y)) x) i j)
      (fun x => (L z).2.1.val i j x / c.kappa) := by
  have ht (k l : Axis) := ((H.tangent_piTensor z l k).mul_left (by simp)
    (H.metric_entry 0 i l)).mul_right (by simp) (H.metric_entry 0 k j)
  have hs := Tangent.sum Finset.univ fun k _ => Tangent.sum Finset.univ fun l _ => ht k l
  simp [← Finset.sum_mul, Matrix.one_apply] at hs
  simp only [Matrix.mul_apply]
  exact hs

theorem tangent_pi_trace :
    Tangent z (fun y x => dot3 (metric c (L y) (C.solve (L y)) x)
      (piTensor c (L y) (C.solve (L y)) x)) 0 := by
  have ht := Tangent.sum Finset.univ fun i _ => Tangent.sum Finset.univ fun j _ =>
    (H.tangent_piTensor z i j).mul_left (by simp) (H.metric_entry 0 i j)
  simpa [Matrix.one_apply, ← Finset.sum_div, (tt_spec (L z).2.1).2.1, Pi.zero_def, dot3] using ht

theorem tangent_K (i j : Axis) :
    Tangent z (fun y => baseTensor C (L y) .curvature [i,j])
      (flatBase c (L z) .curvature [i,j]) := by
  have ht := (H.tangent_pi_trace z).mul_left (by simp [dot3]) (H.metric_entry 0 i j)
  have hd := ((H.tangent_lower z i j).sub (ht.div_const 2)).scale c.gamma
  have hv := hd.mul_right (by simp [dot3]) (H.inv_volume 0)
  simp only [map_zero, flat_metric, Matrix.det_one, Real.sqrt_one, inv_one, mul_one,
    Pi.zero_apply, mul_zero, zero_div, sub_zero] at hv
  convert! hv using 1
  simp only [flatBase, mul_div_assoc]

theorem tangent_base (a : SourceTensor) (l : List Axis) :
    Tangent z (fun y => baseTensor C (L y) a l) (flatBase c (L z) a l) := by
  cases a <;> rcases l with _ | ⟨i, _ | ⟨j, _ | l⟩⟩ <;>
    try exact Tangent.const z 0
  · rw [← flatRicci_TT c _ (H.scalar_first_zero z)]
    exact H.tangent_ricci z i j
  · exact H.tangent_K z i j
  · have hv := (pi_tangent L z).mul_right (by simp) (H.inv_volume 0)
    simpa [baseTensor, flatBase, div_eq_mul_inv] using hv
  · exact (phi_tangent L z).diff (profile_phi L 1 3) i

theorem tangent_factor (a : SourceTensor) (k : ℕ) (l : List Axis) :
    Tangent z (fun y => (covariant (metric c (L y) (C.solve (L y))))^[k]
      (baseTensor C (L y) a) l) (flatDeriv^[k] (flatBase c (L z) a) l) := by
  induction k generalizing l with
  | zero => exact H.tangent_base z a l
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    cases l with
    | nil => exact Tangent.const z 0
    | cons i l =>
      have hz (b : List Axis) (x : Space3) :
          (covariant (metric c (L 0) (C.solve (L 0))))^[k] (baseTensor C (L 0) a) b x = 0 := by
        rw [map_zero, base_zero, Function.iterate_fixed (covariant_zero _) k]
        rfl
      have hc := Tangent.sum Finset.univ fun r : Fin l.length => fun _ =>
        Tangent.sum Finset.univ fun j _ =>
          (ih (l.set r.val j)).mul_left (hz _) (H.gamma 0 j i l[r])
      have ht := ((ih l).diff (H.factor a k 1 l) i).sub hc
      simp only [map_zero, gamma_zero, zero_mul, Finset.sum_const_zero, sub_zero] at ht
      exact ht

theorem factor_first (b : FactorArgs) (x : Space3) :
    fderiv ℝ (fun y => atFactor C (L y) b x) 0 z = flatFactor c (L z) b x := by
  rw [← ray_deriv (H.factor_analytic b x)]
  exact (H.tangent_factor z b.1.field b.1.derivatives b.2 x).deriv

theorem linear_density_eq (ν : Contraction j) (x : Space3) (v : Fin j → E) :
    linearDensity C L ν x v = flatDensity c ν x (L ∘ v) := by
  simp only [linearDensity_apply, H.factor_first, flatDensity, Function.comp_apply]

theorem flat_polarized (ν : Contraction j) (hj : 2 ≤ j) (v : Fin j → E) :
    iteratedFDeriv ℝ j (fun y => ∫ x, ν.density C (L y) x) 0 v =
      ∫ x, ∑ σ : Equiv.Perm (Fin j), flatDensity c ν x (fun i => L (v (σ i))) := by
  rw [H.polarized ν hj v]
  simp_rw [H.linear_density_eq]
  rfl

end PlaneBounds
end QG.Geometry
