import QG.Scalar.Geometry.Radial.Evolution.RadialTensorRicciRemainder
import QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorPrices

/-! Differentiation of the native metric Lie term. Only the frozen
transport and frozen shift strain retain a leading spatial derivative. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private partialD_product partialD_add from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem metricLie_gradient (r : SelectedScalarDirection A K C) {s : ℝ}
    (hs : Energy.Stationary units (r.free s) 0 (r.aux s))
    (hm : MatSmooth 2 (r.metric s)) (a i j : Axis) (x : Space3) :
    partialD (fun y => Hamiltonian.metricLie (r.metric s) (r.shift s) y i j) a x =
      ∑ k, (partialD (r.shift s k) a x * entryD (r.metric s) k i j x +
        r.shift s k x * partialD (entryD (r.metric s) k i j) a x +
        entryD (r.metric s) a k j x * partialD (r.shift s k) i x +
        r.metric s x k j * partialD (partialD (r.shift s k) i) a x +
        entryD (r.metric s) a i k x * partialD (r.shift s k) j x +
        r.metric s x i k * partialD (partialD (r.shift s k) j) a x) := by
  have hV (k : Axis) := (hs.regular _ (auxiliarySlot_mem _ (true,some k))).1 2
  have hVD (k i : Axis) := (partialD_smooth (m := 1) (hV k) i).differentiable one_ne_zero x
  have hMD (k i j : Axis) := (partialD_smooth (m := 1) (hm i j) k).differentiable one_ne_zero x
  let L (k : Axis) : Function3 := r.shift s k * entryD (r.metric s) k i j
  let M (k : Axis) : Function3 := (fun y => r.metric s y k j) * partialD (r.shift s k) i
  let Q (k : Axis) : Function3 := (fun y => r.metric s y i k) * partialD (r.shift s k) j
  have hL (k : Axis) : DifferentiableAt ℝ (L k) x :=
    ((hV k).differentiable (by decide) x).mul (hMD k i j)
  have hM (k : Axis) : DifferentiableAt ℝ (M k) x :=
    ((hm k j).differentiable (by decide) x).mul (hVD k i)
  have hQ (k : Axis) : DifferentiableAt ℝ (Q k) x :=
    ((hm i k).differentiable (by decide) x).mul (hVD k j)
  change partialD (fun y => ∑ k, (L k + M k + Q k) y) a x = _
  calc
    _ = ∑ k, partialD (L k + M k + Q k) a x :=
      partialD_sum Finset.univ (f := fun k => L k + M k + Q k)
        (fun k _ => ((hL k).add (hM k)).add (hQ k)) a
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [partialD_add ((hL k).add (hM k)) (hQ k), partialD_add (hL k) (hM k)]
      have hd : partialD (L k) a x = _ :=
        partialD_product ((hV k).differentiable (by decide) x) (hMD k i j) a
      have hd₁ : partialD (M k) a x = _ :=
        partialD_product ((hm k j).differentiable (by decide) x) (hVD k i) a
      have hd₂ : partialD (Q k) a x = _ :=
        partialD_product ((hm i k).differentiable (by decide) x) (hVD k j) a
      rw [hd, hd₁, hd₂]
      simp only [entryD]
      ring

theorem tensor_metric_shift_remainder (hK : IsCompact K) (hC : 0 ≤ C) (a i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x =>
      partialD (fun y => Hamiltonian.metricLie (r.metric s) (r.shift s) y i j) a x -
      units.kappa * (∑ k, (A.a r.t).2.2 k x *
        partialD (partialD (position (r.free s) (tt i j)) k) a x) -
      r.frozenConformal x * (partialD (partialD (r.shift s j) i) a x +
        partialD (partialD (r.shift s i) j) a x)) := by
  have hV k := aux_value_ray (A := A) (C := C) hK hC (true,some k)
  have hVd a k := aux_gradient_ray (A := A) (C := C) hK hC (true,some k) a
  have hM := metric_ray (A := A) (C := C) hK hC
  have hMd := metric_gradient_ray (A := A) (C := C) hK hC
  have hQ k := (hV k).sub_base_mul weight_nonneg (metric_second_base hK a k i j)
    (fun r x => r.metric_second_deriv hK a k i j x)
  have hU k := ((hV k).base_frozen weight_nonneg).mul_rate weight_nonneg
    ((scalar_hessian_ray (A := A) hK hC false a k).scale (kr i j))
  have hShiftHessian (k l : Axis) (r : SelectedScalarDirection A K C) (x : Space3) :=
    (r.jet (true,some k) [a,l] (by simp) x).differentiableAt
  have hS₁ k := (hM k j).sub_base_mul weight_nonneg (aux_hessian_base hK (true,some k) a i)
    (hShiftHessian k i)
  have hS₂ k := (hM i k).sub_base_mul weight_nonneg (aux_hessian_base hK (true,some k) a j)
    (hShiftHessian k j)
  have h := RateRay.fun_sum Finset.univ fun k _ => ((((((hVd a k).mul weight_nonneg (hMd k i j)).add
    (hQ k)).add (hU k)).add ((hMd a k j).mul weight_nonneg (hVd i k))).add (hS₁ k)).add
    (((hMd a i k).mul weight_nonneg (hVd j k)).add (hS₂ k))
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2, r.metric_smooth_near hK] with s hs hm
  have hH (k : Axis) : partialD (entryD (r.metric s) k i j) a x =
      kr i j * partialD (partialD (r.conformal s) k) a x +
      units.kappa * partialD (partialD (position (r.free s) (tt i j)) k) a x :=
    congrFun (r.metric_word_of_pos s [a,k] (by simp)
      (hs.regular _ (auxiliarySlot_mem _ (false,none))).1 i j) x
  have hV₀ (k : Axis) : r.shift 0 k x = (A.a r.t).2.2 k x :=
    congrArg (fun a : Aux => a.2.2 k x) (r.stationary hK).1
  have hF₁ : (∑ k, r.metric 0 x k j * partialD (partialD (r.shift s k) i) a x) =
      r.frozenConformal x * partialD (partialD (r.shift s j) i) a x := by
    simp [metric_zero hK, Matrix.one_apply, mul_ite, ite_mul]
  have hF₂ : (∑ k, r.metric 0 x i k * partialD (partialD (r.shift s k) j) a x) =
      r.frozenConformal x * partialD (partialD (r.shift s i) j) a x := by
    simp [metric_zero hK, Matrix.one_apply, mul_ite, ite_mul]
  have hL := r.metricLie_gradient hs (hm 2) a i j x
  rw [hL, mul_add (r.frozenConformal x), ← hF₁, ← hF₂]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k, (partialD (r.shift s k) a x * entryD (r.metric s) k i j x +
    (r.shift s k x - r.shift 0 k x) * partialD (entryD (r.metric s) k i j) a x +
    r.shift 0 k x * (kr i j * partialD (partialD (r.conformal s) k) a x) +
    entryD (r.metric s) a k j x * partialD (r.shift s k) i x +
    (r.metric s x k j - r.metric 0 x k j) * partialD (partialD (r.shift s k) i) a x +
    (entryD (r.metric s) a i k x * partialD (r.shift s k) j x +
    (r.metric s x i k - r.metric 0 x i k) * partialD (partialD (r.shift s k) j) a x))) = _
  simp only [hV₀, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hH k]
  ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
