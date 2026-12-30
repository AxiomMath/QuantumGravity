import QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorPrices
import QG.Scalar.Geometry.MassVariation.MassRayScalarTranslationLimit

/-! The derivative in the tensor transport sees the free momentum
principal term and the already priced longitudinal momentum derivative. -/

noncomputable section
open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private longitudinalDerivative from QG.Scalar.Geometry.MassVariation.MassRayScalarTranslationLimit
open private scalarOnly_tensor_fields from QG.Canonical.RadialFields
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private abbrev Y (r : SelectedScalarDirection A K C) (s : ℝ) : ScalarModel.Vector3 := (r.aux s).1.2
private abbrev dY (r : SelectedScalarDirection A K C) : ScalarModel.Vector3 := (nativeAuxiliaryIncrement r.v).1.2

private theorem long_gradient_formula (Y : ScalarModel.Vector3) (hY : ∀ j, ContDiff ℝ 2 (Y j))
    (k i j : Axis) (x : Space3) :
    partialD (longitudinal Y i j) k x =
      partialD (partialD (Y i) j) k x + partialD (partialD (Y j) i) k x -
        2 / 3 * kr i j * ∑ l, partialD (partialD (Y l) l) k x := by
  rw [show longitudinal Y i j = (fun z => radialLongitudinal Y z i j) from funext fun x => by
    simp only [longitudinal, radialLongitudinal, Matrix.of_apply, divergence, add_comm]]
  exact longitudinalDerivative Y hY i j k x

private theorem dY_smooth (r : SelectedScalarDirection A K C) (i : Axis) (n : ℕ) :
    ContDiff ℝ n (r.dY i) :=
  continuation_selected_tangent_smooth A r.t r.w r.hw r.v (fun q x => r.jet q [] (by simp) x)
    (false,some i) n

private theorem long_gradient_hasDerivAt (hK : IsCompact K) (r : SelectedScalarDirection A K C)
    (k i j : Axis) (x : Space3) :
    HasDerivAt (fun s => partialD (longitudinal (r.Y s) i j) k x)
      (partialD (longitudinal r.dY i j) k x) 0 := by
  rw [long_gradient_formula r.dY (fun d => r.dY_smooth d 2)]
  have hd a b := r.jet (false,some a) [k,b] (by simp) x
  have h := ((hd i j).add (hd j i)).sub
    ((HasDerivAt.fun_sum (u := Finset.univ) fun l _ => hd l l).const_mul (2/3 * kr i j))
  apply h.congr_of_eventuallyEq
  filter_upwards [(r.stationary hK).2] with s hs
  exact long_gradient_formula (r.Y s)
    (fun l => (hs.regular _ (auxiliarySlot_mem _ (false,some l))).1 2) k i j x

private theorem long_gradient_ray (hK : IsCompact K) (k i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s =>
      partialD (longitudinal (r.Y s) i j) k) := by
  obtain ⟨D,hD,hSel⟩ := continuation_selected_longitudinal_momentum_orderSeven A hK
  let f : ScalarRay (SelectedScalarDirection A K C) :=
    fun r s => partialD (longitudinal (r.Y s) i j) k
  have hBase (a b : Axis) := aux_hessian_base (A := A) (C := C) hK (false,some a) k b
  have hB : BaseRate f := by
    refine (((hBase i j).add (hBase j i)).sub
      ((BaseRate.fun_sum Finset.univ fun l _ => hBase l l).scale (2/3 * kr i j))).atZero fun r => ?_
    funext x
    have hs := (r.stationary hK).2.self_of_nhds
    exact (long_gradient_formula (r.Y 0)
      (fun l => (hs.regular _ (auxiliarySlot_mem _ (false,some l))).1 2) k i j x).symm
  obtain ⟨B,hB,hB'⟩ := hB
  refine ⟨max B D,hB.trans (le_max_left _ _),fun r => partialD (longitudinal r.dY i j) k,fun r =>
    ⟨long_gradient_hasDerivAt hK r k i j,(hB' r).1.mono (le_max_left _ _),
      (hB' r).2.mono (le_max_left _ _),?_⟩⟩
  obtain ⟨v,_,hJet,hL⟩ := hSel r.t r.ht r.w r.hw
  let U := (nativeAuxiliaryIncrement v).1.2
  have hEq (a : Axis) : r.dY a = U a :=
    funext fun x => (r.jet (false,some a) [] (by simp) x).unique
      (hJet (false,some a) [] (by simp) x)
  have he : r.dY = U := funext hEq
  have hSmooth (n : ℕ) : ContDiff ℝ n (partialD (longitudinal r.dY i j) k) :=
    partialD_smooth (m := n)
      (show ContDiff ℝ (n + 1 : ℕ) (longitudinal r.dY i j) from
        ((partialD_smooth (r.dY_smooth j (n+2)) i).add
          (partialD_smooth (r.dY_smooth i (n+2)) j)).sub
          (contDiff_const.mul (ContDiff.sum (s := Finset.univ)
            fun l _ => partialD_smooth (r.dY_smooth l (n+2)) l))) k
  refine ⟨hSmooth,fun l hl => ?_⟩
  dsimp only
  rw [he, show spatialDerivative (partialD (longitudinal U i j) k) l =
    spatialDerivative (longitudinal U i j) (l ++ [k]) from
      spatialDerivative_append_word (longitudinal U i j) [k] l]
  have h := hL i j (l ++ [k]) (by simp only [List.length_append,List.length_singleton]; omega)
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) r.weight_nonneg)⟩

private theorem momentum_gradient_split (r : SelectedScalarDirection A K C) {s : ℝ}
    (hs : Energy.Stationary units (r.free s) 0 (r.aux s)) (k i j : Axis) (x : Space3) :
    entryD (r.momentum s) k i j x =
      units.kappa⁻¹ * partialD (velocity (r.free s) (tt i j)) k x +
      partialD (longitudinal (r.Y s) i j) k x := by
  have he : (fun x => r.momentum s x i j) =
      (units.kappa⁻¹ • velocity (r.free s) (tt i j)) + longitudinal (r.Y s) i j := by
    funext x
    simp only [momentum, Fields.momentum, Matrix.of_apply, Energy.data, Energy.potentials,
      longitudinal, divergence, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hF := (velocity_smooth_order (r.free_smooth s) (tt i j) 1).differentiable one_ne_zero x
  have hL : DifferentiableAt ℝ (longitudinal (r.Y s) i j) x := longitudinal_diff (fun a => (hs.regular _ (auxiliarySlot_mem _ (false,some a))).1 2) i j x
  rw [entryD, he, partialD, fderiv_add (hF.const_smul units.kappa⁻¹) hL, _root_.add_apply]
  simp only [fderiv_const_smul_field]
  rfl

theorem tensor_momentum_transport_remainder (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x =>
      units.kappa * Hamiltonian.momentumLie (r.momentum s) (r.shift s) x i j -
      ∑ k, (A.a r.t).2.2 k x * partialD (velocity (r.free s) (tt i j)) k x) := by
  have hV (k : Axis) := aux_value_ray (A := A) (C := C) hK hC (true,some k)
  have hVd k a := aux_gradient_ray (A := A) (C := C) hK hC (true,some a) k
  have hP := momentum_ray (A := A) (C := C) hK hC
  have hBase (k : Axis) : BaseRate (fun (r : SelectedScalarDirection A K C) s =>
      partialD (velocity (r.free s) (tt i j)) k) := by
    refine (RateRay.zero (N := weight)).base.atZero fun r => ?_
    simp only [r.free_zero,(scalarOnly_tensor_fields (A.lift r.t).1 i j).2,partialD_zero]
    rfl
  have hDiff (k : Axis) (r : SelectedScalarDirection A K C) (x : Space3) :=
    (r.free_velocity_word (tt i j) [k] x).differentiableAt
  have hSum := RateRay.fun_sum Finset.univ fun k _ =>
    (((((hV k).sub_base_mul weight_nonneg (hBase k) (hDiff k)).add
      (((hV k).mul_rate weight_nonneg (long_gradient_ray hK k i j)).scale units.kappa)).add
      (((hVd k k).mul weight_nonneg (hP i j)).scale units.kappa)).sub
      (((hP k j).mul weight_nonneg (hVd k i)).scale units.kappa)).sub
      (((hP i k).mul weight_nonneg (hVd k j)).scale units.kappa)
  refine hSum.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  have hκ := (kappa_pos units).ne'
  have hS (k : Axis) : r.shift 0 k x = (A.a r.t).2.2 k x :=
    congrArg (fun a : Aux => a.2.2 k x) (r.stationary hK).1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k, ((r.shift s k x - r.shift 0 k x) *
      partialD (velocity (r.free s) (tt i j)) k x +
      units.kappa * (r.shift s k x * partialD (longitudinal (r.Y s) i j) k x) +
      units.kappa * (partialD (r.shift s k) k x * r.momentum s x i j) -
      units.kappa * (r.momentum s x k j * partialD (r.shift s i) k x) -
      units.kappa * (r.momentum s x i k * partialD (r.shift s j) k x))) = _
  simp only [Hamiltonian.momentumLie, Matrix.of_apply, r.momentum_gradient_split hs, hS,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hκ]
  ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
