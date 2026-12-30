import QG.Scalar.Geometry.Radial.Evolution.RadialScalarSourcePrice
import QG.Scalar.Geometry.Radial.Evolution.RadialScalarCurvatureInputs
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedDensityInputs
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedLongitudinalPrice

/-! The conformal and lapse Hessians on the original stationary branch.
The priced directional derivatives are taken on the same completed
Dirichlet tangent furnished by the stationary first variation. -/

noncomputable section
open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Geometry.SpatialSimilarity (scalarResidual)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem flatConnection_metric_word (r : SelectedScalarDirection A K C) (s : ℝ)
    (h : MatSmooth 2 (r.metric s)) (x : Space3) (k a i j : Axis) :
    flatConnectionDerivative (r.metric s) x k a i j =
      ((spatialDerivative (fun z => r.metric s z a j) [k,i] x +
        spatialDerivative (fun z => r.metric s z a i) [k,j] x) -
        spatialDerivative (fun z => r.metric s z i j) [k,a] x) * (2 : ℝ)⁻¹ := by
  rw [flatConnectionDerivative, partialD_flatGamma h]
  exact div_eq_mul_inv _ _

theorem flatConnection_base (hK : IsCompact K) (k a i j : Axis) :
    BaseRate (fun (r : SelectedScalarDirection A K C) s x =>
      flatConnectionDerivative (r.metric s) x k a i j) := by
  have h₁ := metric_second_base (A := A) (C := C) hK k i a j
  have h₂ := metric_second_base (A := A) (C := C) hK k j a i
  have h₃ := metric_second_base (A := A) (C := C) hK k a i j
  refine (((h₁.add h₂).sub h₃).scale (2 : ℝ)⁻¹).atZero fun r => ?_
  funext x
  have hm := (r.metric_smooth_near hK).self_of_nhds
  rw [flatConnection_metric_word r 0 (hm 2)]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem flatConnection_diff (hK : IsCompact K) (k a i j : Axis)
    (r : SelectedScalarDirection A K C) (x : Space3) :
    DifferentiableAt ℝ (fun s => flatConnectionDerivative (r.metric s) x k a i j) 0 := by
  have h₁ := r.metric_second_deriv hK k i a j x
  have h₂ := r.metric_second_deriv hK k j a i x
  have h₃ := r.metric_second_deriv hK k a i j x
  apply (((h₁.add h₂).sub h₃).mul_const (2 : ℝ)⁻¹).congr_of_eventuallyEq
  filter_upwards [r.metric_smooth_near hK] with s hs
  exact flatConnection_metric_word r s (hs 2) x k a i j

private theorem ricci_eventually (hK : IsCompact K) (r : SelectedScalarDirection A K C)
    (x : Space3) (i j : Axis) :
    (fun s => ricci3 (r.metric s) x i j) =ᶠ[𝓝 0] fun s =>
      radialRicciSecond (r.metric s x)⁻¹ (flatConnectionDerivative (r.metric s) x) i j +
        radialRicciFirst (r.metric s x)⁻¹ (fun k => matD (r.metric s) k x) i j := by
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with s hs hstat
  exact radial_ricci_jet_split _ (hs 2) (hstat.margins x).1.det_pos.ne' i j

theorem ricci_base (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    BaseRate (fun (r : SelectedScalarDirection A K C) s x => ricci3 (r.metric s) x i j) :=
  (radial_ricci_base weight_nonneg (metric_inverse_ray hK hC) (metric_gradient_ray hK hC)
    (flatConnection_base hK) i j).eventuallyEq fun r x => (r.ricci_eventually hK x i j).symm

theorem ricci_diff (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis)
    (r : SelectedScalarDirection A K C) (x : Space3) :
    DifferentiableAt ℝ (fun s => ricci3 (r.metric s) x i j) 0 :=
  (radial_ricci_ray_derivative weight_nonneg (metric_inverse_ray hK hC) (metric_gradient_ray hK hC)
    (flatConnection_diff hK) i j r x).congr_of_eventuallyEq (r.ricci_eventually hK x i j)

theorem scalar_source_rays (hK : IsCompact K) (hC : 0 ≤ C) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x => grad2 (r.conformal s) x) ∧
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x => grad2 (r.lapse s) x) := by
  have hEq (r : SelectedScalarDirection A K C) :
      ∀ᶠ s : ℝ in 𝓝 0, ContDiff ℝ 2 (r.conformal s) ∧
        (∀ j, ContDiff ℝ 2 ((Energy.potentials (r.aux s)).Y j)) ∧
        ∀ x, 0 < (r.metric s x).det ∧
          scalarResidual units (Energy.data (r.free s)) (Energy.potentials (r.aux s)) x = 0 ∧
          (Hamiltonian.generator units (Energy.data (r.free s)) (Energy.potentials (r.aux s))
            (r.lapse s) (r.shift s) x).momentum.trace = 0 := by
    filter_upwards [(r.stationary hK).2] with s hs
    refine ⟨(hs.regular _ (auxiliarySlot_mem _ (false,none))).1 2,
      fun j => (hs.regular _ (auxiliarySlot_mem _ (false,some j))).1 2, fun x => ⟨
        (hs.margins x).1.det_pos, (stationary_adm_equations (r.free_smooth s) hs x).1, ?_⟩⟩
    rw [Hamiltonian.momentum_trace]
    exact congrFun (stationary_preserves_gauge (r.free_smooth s) hs) (none,x)
  have hn : CoefficientRay (weight (A := A) (K := K) (C := C)) lapse :=
    (CoefficientRay.const weight_nonneg 1).add (aux_value_ray hK hC (true,none))
  have hnD (k : Axis) : RateRay (weight (A := A) (K := K) (C := C))
      (fun r s => partialD (r.lapse s) k) := by
    refine (aux_gradient_ray hK hC (true,none) k).eventuallyEq fun r x =>
      Eventually.of_forall fun s => ?_
    change partialD (auxiliarySlot (r.aux s) (true,none)) k x =
      partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) k x
    simp only [partialD, fderiv_const_add]
  have hnDD (r : SelectedScalarDirection A K C) (s : ℝ) (k l : Axis) :
      partialD (partialD (r.lapse s) l) k =
        partialD (partialD (auxiliarySlot (r.aux s) (true,none)) l) k := by
    congr 1
    funext x
    change partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) l x = _
    simp only [partialD, fderiv_const_add]
  exact radial_scalar_source_rays units weight weight_nonneg free (fun r s => Energy.potentials (r.aux s))
    lapse shift frozenConformal (fun r x => (r.frozenConformal x)⁻¹)
    free_smooth (fun r x => mul_inv_cancel₀ (zero_lt_one.trans_le (r.frozenConformal_ge_one x)).ne') hEq
    (frozenConformal_price hK) (frozen_inverse_price hK) (fun r => r.inverse_zero hK)
    (metric_ray hK hC) (metric_inverse_ray hK hC) (metric_gradient_ray hK hC) (momentum_ray hK hC)
    (det_inverse_ray hK hC) (volume_inverse_ray hK hC) (free_velocity_ray hK sc)
    (free_gradient_ray hK sc) hn hnD (fun k i => aux_gradient_ray hK hC (true,some i) k)
    (fun k l => (aux_hessian_base hK (true,none) k l).atZero (fun r => (hnDD r 0 k l).symm))
    (fun k l r x => by
      simp only [hnDD]
      exact (r.jet (true,none) [k,l] (by simp) x).differentiableAt)
    (ricci_base hK hC) (ricci_diff hK hC) (flatConnection_base hK) (flatConnection_diff hK)

end SelectedScalarDirection

/-- On compact actual continuation dates, both flat scalar Laplacians
of the original stationary tangent satisfy the spatial Lebesgue H⁶
bound with the order-six free energy norm. -/
theorem continuation_selected_scalar_source_orderSix
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ C * xNorm 6 w →
      (∀ q (l : List Axis), l.length ≤ 4 → ∀ x,
        HasDerivAt (fun s : ℝ => spatialDerivative (auxiliarySlot (A.solve t (A.y t+s • w)) q) l x)
          (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l x) 0) →
      ∀ b : Bool, RadialRateJets (B * xNorm 6 w)
        (grad2 (auxiliarySlot (nativeAuxiliaryIncrement v) (b,none))) := by
  let I := SelectedScalarDirection A K C
  have h := SelectedScalarDirection.scalar_source_rays (A := A) hK hC
  have hd (b : Bool) (r : I) (x : Space3) :
      HasDerivAt (fun s => grad2 (auxiliarySlot (r.aux s) (b,none)) x)
        (grad2 (auxiliarySlot (nativeAuxiliaryIncrement r.v) (b,none)) x) 0 :=
    radial_hasDerivAt_grad2 x (fun i => r.jet (b,none) [i,i] (by simp) x)
  obtain ⟨B,hB,hFirst⟩ := h.1.derivative (hd false)
  have hSecond : RateRay SelectedScalarDirection.weight
      (fun (r : I) s x => grad2 (auxiliarySlot (r.aux s) (true,none)) x) := by
    refine h.2.eventuallyEq fun r x => Filter.Eventually.of_forall fun s => ?_
    simp only [SelectedScalarDirection.lapse, grad2]
    apply Finset.sum_congr rfl
    intro i _
    have he : partialD (r.lapse s) i = partialD (auxiliarySlot (r.aux s) (true,none)) i := by
      funext z
      change partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) i z = _
      simp only [partialD, fderiv_const_add]
    rw [he]
  obtain ⟨D,hD,hSecond⟩ := hSecond.derivative (hd true)
  refine ⟨max B D, hB.trans (le_max_left _ _), fun t ht w hw v hv hjet b => ?_⟩
  let r : I := ⟨t,ht,w,hw,v,hv,hjet⟩
  cases b
  · exact (hFirst r).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) r.weight_nonneg)
  · exact (hSecond r).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) r.weight_nonneg)

/-- With the existing Dirichlet Hessian bound this gives both scalar
Hessians through six commuted words on the actual selected tangent. -/
theorem continuation_selected_scalar_hessian_orderSix
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) {C : ℝ} (hC : 0 ≤ C) :
    ∃ G ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ C * xNorm 6 w →
      (∀ q (l : List Axis), l.length ≤ 4 → ∀ x,
        HasDerivAt (fun s : ℝ => spatialDerivative (auxiliarySlot (A.solve t (A.y t+s • w)) q) l x)
          (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l x) 0) →
      ∀ (b : Bool) (i j : Axis), RadialRateJets (G * xNorm 6 w)
        (partialD (partialD (auxiliarySlot (nativeAuxiliaryIncrement v) (b,none)) j) i) := by
  obtain ⟨B,hB,h⟩ := continuation_selected_scalar_source_orderSix A hK hC
  obtain ⟨G,hG,hh⟩ := continuation_selected_scalar_hessian_orderSix_of_source A hK (C := C) hB
  refine ⟨G,hG,fun t ht w hw v hv hjet => ?_⟩
  exact hh t ht w hw v hv (fun q x => hjet q [] (by simp) x) (h t ht w hw v hv hjet)

/-- A common selected tangent realizes both scalar Hessian prices and
the order-seven longitudinal momentum price. -/
theorem continuation_selected_scalar_and_longitudinal_prices
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ B * xNorm 6 w ∧
        (∀ q (l : List Axis), l.length ≤ 4 → ∀ x,
          HasDerivAt (fun s : ℝ => spatialDerivative (auxiliarySlot (A.solve t (A.y t+s • w)) q) l x)
            (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l x) 0) ∧
        (∀ (b : Bool) (i j : Axis), RadialRateJets (B * xNorm 6 w)
          (partialD (partialD (auxiliarySlot (nativeAuxiliaryIncrement v) (b,none)) j) i)) ∧
        ∀ i j (l : List Axis), l.length ≤ 7 →
          let f := spatialDerivative (longitudinal (nativeAuxiliaryIncrement v).1.2 i j) l
          MemLp f 2 volume ∧ lpNorm f 2 volume ≤ B * xNorm 6 w := by
  obtain ⟨C,hC,hLong⟩ := continuation_selected_longitudinal_momentum_orderSeven A hK
  obtain ⟨G,hG,hScalar⟩ := continuation_selected_scalar_hessian_orderSix A hK hC
  refine ⟨max C G, hC.trans (le_max_left _ _), fun t ht w hw => ?_⟩
  obtain ⟨v,hv,hjet,hL⟩ := hLong t ht w hw
  have hLC := mul_le_mul_of_nonneg_right (le_max_left C G) (xNorm_nonneg 6 w)
  have hSC := mul_le_mul_of_nonneg_right (le_max_right C G) (xNorm_nonneg 6 w)
  exact ⟨v,hv.trans hLC,hjet,fun b i j => (hScalar t ht w hw v hv hjet b i j).mono hSC,
    fun i j l hl => ⟨(hL i j l hl).1, (hL i j l hl).2.trans hLC⟩⟩

end QG.Scalar.Geometry.Dirichlet
