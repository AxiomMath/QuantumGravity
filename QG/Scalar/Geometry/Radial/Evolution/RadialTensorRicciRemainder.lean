import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedScalarSource
import QG.Geometry.Constraints.WeightedTT

/-! Native Ricci at a conformal centre. Its only unpriced derivative
is the flat Laplacian of the free TT configuration. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace SelectedScalarDirection
variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

theorem scalar_hessian_ray (hK : IsCompact K) (hC : 0 ≤ C) (b : Bool) (i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s =>
      partialD (partialD (auxiliarySlot (r.aux s) (b,none)) j) i) := by
  obtain ⟨B,hB,h⟩ := aux_hessian_base (A := A) (C := C) hK (b,none) i j
  obtain ⟨G,hG,hPrice⟩ := continuation_selected_scalar_hessian_orderSix A hK hC
  refine ⟨max B G,hB.trans (le_max_left _ _),
    fun r => partialD (partialD (auxiliarySlot (nativeAuxiliaryIncrement r.v) (b,none)) j) i,
    fun r => ⟨r.jet (b,none) [i,j] (by simp), (h r).1.mono (le_max_left _ _),
      (h r).2.mono (le_max_left _ _), ?_⟩⟩
  exact (hPrice r.t r.ht r.w r.hw r.v r.hv r.jet b i j).mono
    (mul_le_mul_of_nonneg_right (le_max_right _ _) r.weight_nonneg)

private theorem metric_flatRicci (r : SelectedScalarDirection A K C) (s : ℝ)
    (hs : Energy.Stationary units (r.free s) 0 (r.aux s))
    (hm : MatSmooth 2 (r.metric s)) (i j : Axis) (x : Space3) :
    flatRicci (r.metric s) i j x =
      -(units.kappa / 2) * grad2 (position (r.free s) (tt i j)) x -
      (partialD (partialD (r.conformal s) i) j x + kr i j * grad2 (r.conformal s) x) / 2 := by
  have hq := (free_transverse (r.free_smooth s))
  have hSym (x : Space3) (i j : Axis) : r.metric s x i j = r.metric s x j i := by
    change (1 + r.conformal s x) * kr i j + units.kappa * position (r.free s) (tt i j) x =
      (1 + r.conformal s x) * kr j i + units.kappa * position (r.free s) (tt j i) x
    rw [(Energy.tensor_fields_symm (r.free_smooth s) i j).1]
    simp [kr, eq_comm]
  have hU := (hs.regular _ (auxiliarySlot_mem _ (false,none))).1
  have hD (k i j : Axis) :
      entryD (r.metric s) k i j = fun x =>
        kr i j * partialD (r.conformal s) k x +
          units.kappa * partialD (position (r.free s) (tt i j)) k x := by
    funext x
    exact congrFun (r.metric_word_of_pos s [k] (by simp) hU i j) x
  have hDiv (j : Axis) : flatDiv (r.metric s) j = partialD (r.conformal s) j := by
    funext x
    unfold flatDiv
    simp only [hD, Finset.sum_add_distrib, ← Finset.mul_sum, hq.2.1 j x, mul_zero, add_zero]
    simp [kr, ite_mul, eq_comm]
  have hGrad : grad2 (fun x => r.metric s x i j) x =
      kr i j * grad2 (r.conformal s) x + units.kappa * grad2 (position (r.free s) (tt i j)) x := by
    simp only [grad2]
    simp_rw [show ∀ k, partialD (fun x => r.metric s x i j) k =
        spatialDerivative (fun x => r.metric s x i j) [k] from fun _ => rfl,
      show ∀ k, partialD (spatialDerivative (fun x => r.metric s x i j) [k]) k =
        spatialDerivative (fun x => r.metric s x i j) [k,k] from fun _ => rfl,
      fun k => r.metric_word_of_pos s [k,k] (by simp) hU i j]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      spatialDerivative, List.foldr_cons, List.foldr_nil]
  have hTraceD : partialD (fun x => ∑ k, r.metric s x k k) i =
      fun x => 3 * partialD (r.conformal s) i x := by
    funext x
    rw [partialD_sum Finset.univ (fun k _ => (hm k k).differentiable (by simp) x)]
    change (∑ k, entryD (r.metric s) i k k x) = _
    simp [hD, kr, Finset.sum_add_distrib, ← Finset.mul_sum, hq.1 i x, Axis]
  rw [flatRicci_formula hm hSym, hDiv, hDiv, hTraceD, partialD_scale, hGrad,
    congrFun (partialD_comm (hU 2) j i) x]
  ring

private theorem frozen_ricci_second (b : ℝ) (H : Metric3) (x : Space3) (i j : Axis) :
    radialRicciSecond (b • (1 : Mat3)) (flatConnectionDerivative H x) i j =
      b * flatRicci H i j x := by
  simp only [radialRicciSecond, flatRicci, flatConnectionDerivative, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp

theorem ricci_remainder (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x => ricci3 (r.metric s) x i j +
      (r.frozenConformal x)⁻¹ * (units.kappa / 2) * grad2 (position (r.free s) (tt i j)) x) := by
  have hB := metric_inverse_ray (A := A) (C := C) hK hC
  have hb := frozen_inverse_price (A := A) (C := C) hK
  have hF (k a : Axis) := (flatConnection_base (A := A) (C := C) hK k a i j).sub
    (flatConnection_base (A := A) (C := C) hK j a i k)
  have hE (k a : Axis) := (hB k a).sub (hb.scale (kr k a))
  have hZ (k a : Axis) (r : SelectedScalarDirection A K C) (x : Space3) :
      (r.metric 0 x)⁻¹ k a - kr k a * (r.frozenConformal x)⁻¹ = 0 := by
    rw [r.inverse_zero hK]
    simp [kr, Matrix.one_apply, mul_comm]
  have hErr := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun a _ =>
    (hE k a).zero_mul_frozen weight_nonneg (hZ k a)
      (fun r x => (r.flatConnection_diff hK k a i j x).sub (r.flatConnection_diff hK j a i k x))
      (hF k a)
  have hFirst := radial_ricci_first_price weight_nonneg hB (metric_gradient_ray hK hC) i j
  have hU := (scalar_hessian_ray (A := A) hK hC false j i).add
    (((scalar_source_rays (A := A) (C := C) hK hC).1).scale (kr i j))
  refine ((hErr.add hFirst).sub (hb.mul_rate weight_nonneg (hU.scale (1/2)))).eventuallyEq
    fun r x => ?_
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with s hm hs
  let F := flatConnectionDerivative (r.metric s) x
  let b := (r.frozenConformal x)⁻¹
  let E (k a : Axis) := F k a i j - F j a i k
  change (∑ k, ∑ a, ((r.metric s x)⁻¹ k a - kr k a * b) * E k a) +
      radialRicciFirst (r.metric s x)⁻¹ (fun k => matD (r.metric s) k x) i j -
      b * (1 / 2 * (partialD (partialD (r.conformal s) i) j x + kr i j * grad2 (r.conformal s) x)) =
    ricci3 (r.metric s) x i j + b * (units.kappa / 2) * grad2 (position (r.free s) (tt i j)) x
  have hFroz : (∑ k, ∑ a, (kr k a * b) * E k a) = b * flatRicci (r.metric s) i j x := by
    calc
      _ = radialRicciSecond (b • (1 : Mat3)) F i j := by
        simp only [radialRicciSecond, Matrix.smul_apply, smul_eq_mul, E, Matrix.one_apply, kr]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
      _ = _ := frozen_ricci_second b (r.metric s) x i j
  rw [radial_ricci_jet_split _ (hm 2) (hs.margins x).1.det_pos.ne' i j]
  simp only [sub_mul, Finset.sum_sub_distrib, hFroz]
  rw [r.metric_flatRicci s hs (hm 2) i j x]
  simp only [radialRicciSecond, E, F]
  ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
