import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricPrices

/-! The tensor metric gradient on the actual selected tangent. The
longitudinal shift strain is kept explicit for screening. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private partialD_add partialD_product from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder

set_option backward.isDefEq.respectTransparency false

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- The shift component of the same stationary tangent used in the
scalar and longitudinal Hessian estimates. -/
def tangentShift (r : SelectedScalarDirection A K C) (i : Axis) : Function3 :=
  auxiliarySlot (nativeAuxiliaryIncrement r.v) (true, some i)

theorem gen_tensor_metric_gradient_priced (hK : IsCompact K) (hC : 0 ≤ C) (a i j : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ d : SelectedScalarDirection A K C → Function3, ∀ r,
      RadialRateJets (B * r.weight) (d r) ∧ ∀ x,
      HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x)
        (d r x + radialPrincipalWeight A r.t x (tt i j) none *
          partialD (velocity r.w (tt i j)) a x +
          (∑ k, (A.a r.t).2.2 k x *
            partialD (partialD (position r.w (tt i j)) k) a x) +
          units.kappa⁻¹ * (r.frozenConformal x *
            (partialD (partialD (r.tangentShift j) i) a x +
              partialD (partialD (r.tangentShift i) j) a x))) 0 := by
  obtain ⟨B, hB, d, hd⟩ := tensor_metric_remainder (A := A) hK hC a i j
  refine ⟨B, hB, d, fun r => ⟨(hd r).2.2.2, fun x => ?_⟩⟩
  have hV := (r.free_velocity_word (tt i j) [a] x).const_mul
    (radialPrincipalWeight A r.t x (tt i j) none)
  have hQ := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (r.free_position_word (tt i j) [a,k] x).const_mul ((A.a r.t).2.2 k x)
  have hShift (k l : Axis) :
      HasDerivAt (fun s => partialD (partialD (r.shift s k) l) a x)
        (partialD (partialD (r.tangentShift k) l) a x) 0 :=
    r.jet (true,some k) [a,l] (by simp) x
  have hS := (((hShift j i).add (hShift i j)).const_mul (r.frozenConformal x)).const_mul
    units.kappa⁻¹
  apply ((((hd r).1 x).add hV).add hQ |>.add hS).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply,spatialDerivative,List.foldr_cons,List.foldr_nil]
  ring


/-- The strain before projection, using the pointwise tangent of the
selected shift rather than a separate elliptic representative. -/
def tangentShiftStrain (r : SelectedScalarDirection A K C) (i j : Axis) : Function3 :=
  partialD (r.tangentShift j) i + partialD (r.tangentShift i) j

/-- Commuting the physical gradient onto the product of the frozen
conformal coefficient and the shift strain costs only order-six jets. -/
theorem gen_tensor_metric_gradient_screen_input (hK : IsCompact K) (hC : 0 ≤ C)
    (a i j : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ d : SelectedScalarDirection A K C → Function3, ∀ r,
      RadialRateJets (B * r.weight) (d r) ∧ ∀ x,
      HasDerivAt (fun s => partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x)
        (d r x + radialPrincipalWeight A r.t x (tt i j) none *
          partialD (velocity r.w (tt i j)) a x +
          (∑ k, (A.a r.t).2.2 k x *
            partialD (partialD (position r.w (tt i j)) a) k x) +
          units.kappa⁻¹ * partialD (r.frozenConformal * r.tangentShiftStrain i j) a x) 0 := by
  obtain ⟨B, hB, d, hd⟩ := gen_tensor_metric_gradient_priced (A := A) hK hC a i j
  obtain ⟨D, hD, hCoeff⟩ := centre_word_price (A := A) hK
  obtain ⟨G, hG, hAux⟩ := continuation_selected_auxiliary_variation_prices A hK hC
  let M := ‖units.kappa⁻¹‖ * (64 * (D * (G+G)))
  refine ⟨B + M, add_nonneg hB (by dsimp only [M]; positivity), fun r =>
    d r - units.kappa⁻¹ • (partialD r.frozenConformal a * r.tangentShiftStrain i j), fun r => ?_⟩
  have hq : partialD r.frozenConformal a =
      partialD (auxiliarySlot (A.a r.t) (false,none)) a := by
    funext x
    change partialD (fun y => 1 + (A.a r.t).1.1 y) a x = _
    simp only [partialD, fderiv_const_add]
    rfl
  have hD' : RadialCoefficientJets D (partialD r.frozenConformal a) := by
    rw [hq]
    exact (hCoeff r.t r.ht (false,none) [a] (by simp)).1
  have hV (k l : Axis) : RadialRateJets (G * r.weight) (partialD (r.tangentShift k) l) :=
    (hAux r.t r.ht r.w r.hw r.v r.hv (fun q x => r.jet q [] (by simp) x) (true,some k)).2 l
  have hS : RadialRateJets ((G+G) * r.weight) (r.tangentShiftStrain i j) := by
    rw [add_mul]
    exact (hV j i).add (hV i j)
  have hP : RadialRateJets (64 * (D * ((G+G) * r.weight)))
      (partialD r.frozenConformal a * r.tangentShiftStrain i j) :=
    ⟨fun n => (hD'.smooth n).mul (hS.smooth n), fun l hl =>
      radial_ordered_rate_product_price hD'.smooth hS.smooth hD
        (mul_nonneg (add_nonneg hG hG) r.weight_nonneg) hD'.bound hS.bound l hl⟩
  constructor
  · have h := (hd r).1.sub (hP.scale units.kappa⁻¹)
    convert h using 1
    dsimp only [M]
    ring
  · intro x
    have hCon : DifferentiableAt ℝ r.frozenConformal x := by
      refine (differentiableAt_const (c := 1)).add ?_
      exact (((A.lift r.t).2.2.2.2.2.1.regular _
        (auxiliarySlot_mem _ (false,none))).1 1).differentiable one_ne_zero x
    have hStrain := partialD_product hCon ((hS.smooth 1).differentiable one_ne_zero x) a
    have hAdd : partialD (r.tangentShiftStrain i j) a x =
        partialD (partialD (r.tangentShift j) i) a x +
          partialD (partialD (r.tangentShift i) j) a x :=
      partialD_add (((hV j i).smooth 1).differentiable one_ne_zero x)
        (((hV i j).smooth 1).differentiable one_ne_zero x) a
    have hComm (k : Axis) :
        partialD (partialD (position r.w (tt i j)) k) a x =
          partialD (partialD (position r.w (tt i j)) a) k x :=
      congrFun (partialD_comm (position_smooth_order r.hw (tt i j) 2) k a) x
    apply ((hd r).2 x).congr_deriv
    simp only [hStrain, hAdd, hComm, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
