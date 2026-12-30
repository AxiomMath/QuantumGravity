import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarSources
import QG.Scalar.Geometry.Radial.Regularity.RadialNoLossMomentumInput
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorStress

/-! The differentiated elliptic sources on the actual selected ADM ray. -/

noncomputable section
open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.NoLoss
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Geometry.SpatialSimilarity (scalarResidual)
open QG.Scalar.Geometry.Dirichlet.HighScalar
  (CoefficientRay RateRay BaseRate CoefficientJets RateJets ValueJets radial_scalar_source_rays
    radial_christoffel_rate_price)

open private flat_connection_second_ray ricci_ray from QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorStress
open private centre_word_price from QG.Scalar.Geometry.Radial.Regularity.RadialNoLossInputs
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private gammaJet gammaJet_eq momentum_divergence_of_adm energy_momentum_divergence
  radial_hasDerivAt_vectorLap from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

theorem rate_differentiable {ι : Type*} {m : ℕ} {N : ι → ℝ} {f : ScalarRay ι}
    (hf : RateRay m N f) (r : ι) (x : Space3) :
    DifferentiableAt ℝ (fun s => f r s x) 0 := by
  obtain ⟨_, _, _, h⟩ := hf
  exact ((h r).1 x).differentiableAt

theorem rate_derivative {ι : Type*} {m : ℕ} {N : ι → ℝ} {f : ScalarRay ι}
    {d : ι → Function3} (hf : RateRay m N f)
    (hd : ∀ r x, HasDerivAt (fun s => f r s x) (d r x) 0) :
    ∃ B ≥ 0, ∀ r, RateJets m (B * N r) (d r) := by
  obtain ⟨B, hB, u, h⟩ := hf
  exact ⟨B, hB, fun r => (show u r = d r from
    funext fun x => ((h r).1 x).unique (hd r x)) ▸ (h r).2.2.2⟩

theorem frozen_conformal_ray (hK : IsCompact K) (m : ℕ) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) (fun r _ => r.frozenConformal) := by
  obtain ⟨B,hB,hCentre⟩ := centre_word_price (A := A) hK m
  refine (CoefficientRay.const (weight_nonneg m) 1).add
    (CoefficientRay.frozen (weight_nonneg m) ⟨B,hB,fun r => ?_⟩)
  exact ⟨(hCentre r.t r.ht (false,none) [] (by simp)).1, (hCentre r.t r.ht (false,none) [] (by simp)).2.1⟩

theorem frozen_inverse_ray (hK : IsCompact K) (m : ℕ) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C))
      (fun r _ x => (r.frozenConformal x)⁻¹) := by
  simpa only [Real.rpow_neg_one] using CoefficientRay.frozen (weight_nonneg m)
    (frozen_negative_power (A := A) (K := K) (C := C) hK m (-1) (by norm_num))

theorem lapse_hessian_loss_one_ray (hK : IsCompact K) {m : ℕ} (hm : 6 ≤ m) (k l : Axis) :
    RateRay m (HighScalar.weight m (A := A) (K := K) (C := C))
      (fun r s => partialD (partialD (r.lapse s) l) k) := by
  refine (HighScalar.aux_second_ray hK hm (true,none) k l).eventuallyEq fun r x =>
    .of_forall fun s => congrFun (congrArg (fun f : Function3 => partialD f k) ?_) x
  funext y
  change partialD (auxiliarySlot (r.aux s) (true,none)) l y =
    partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) l y
  simp only [partialD, fderiv_const_add]

theorem scalar_source_rays (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s => grad2 (r.conformal s)) ∧
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s => grad2 (r.lapse s)) := by
  let I := SelectedScalarDirection A K C
  have hEq (r : I) :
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
  have hEN := lapse_hessian_loss_one_ray (A := A) (C := C) hK hm
  have hR := ricci_ray (A := A) (C := C) hK hC hm
  have hF := flat_connection_second_ray (A := A) (C := C) hK hm
  exact radial_scalar_source_rays units (weight m) (weight_nonneg m)
    SelectedScalarDirection.free (fun (r : I) s => Energy.potentials (r.aux s))
    SelectedScalarDirection.lapse SelectedScalarDirection.shift SelectedScalarDirection.frozenConformal
    (fun r x => (r.frozenConformal x)⁻¹) SelectedScalarDirection.free_smooth
    (fun r x => mul_inv_cancel₀ (zero_lt_one.trans_le (r.frozenConformal_ge_one x)).ne') hEq
    (frozen_conformal_ray hK m) (frozen_inverse_ray hK m) (fun r => r.inverse_zero hK)
    (metric_ray hK hC hm) (metric_inverse_ray hK hC hm) (metric_gradient_ray hK hC hm)
    (momentum_ray hK hC hm) (det_inverse_ray hK hC hm) (volume_inverse_ray hK hC hm)
    (free_scalar_profile_ray hK m none) (fun k => free_scalar_profile_ray hK m (some k))
    (lapse_value_ray hK hC hm) (lapse_gradient_ray hK hC hm)
    (fun k i => aux_gradient_ray hK hC hm (true,some i) k)
    (fun k l => BaseRate.of_rate (hEN k l)) (fun k l => rate_differentiable (hEN k l))
    (fun k l => BaseRate.of_rate (hR k l)) (fun k l => rate_differentiable (hR k l))
    (fun k l i j => BaseRate.of_rate (hF k l i j)) (fun k l i j => rate_differentiable (hF k l i j))

private def vectorSource (r : SelectedScalarDirection A K C) (j : Axis) (s : ℝ) (x : Space3) : ℝ :=
  (2 : ℝ)⁻¹ * (∑ k, (r.metric s x)⁻¹ j k *
    (velocity (r.free s) sc x * partialD (position (r.free s) sc) k x)) -
  ∑ k, ∑ l, gammaJet (r.metric s x)⁻¹ (fun a => matD (r.metric s) a x) j k l *
    r.momentum s x k l

private theorem vector_source_eq (r : SelectedScalarDirection A K C) {s : ℝ}
    (hs : Energy.Stationary units (r.free s) 0 (r.aux s)) (x : Space3) (j : Axis) :
    vectorSource r j s x = vectorLap (Energy.potentials (r.aux s)).Y j x := by
  let z := Energy.data (r.free s)
  let p := Energy.potentials (r.aux s)
  have hdet : (z.metric units p x).det ≠ 0 := (hs.margins x).1.det_pos.ne'
  have hAdm := momentum_divergence_of_adm units z p x hdet
    (stationary_adm_equations (r.free_smooth s) hs x).2 j
  have hdiv := energy_momentum_divergence units (r.free_smooth s) p
    (fun k => (hs.regular _ (auxiliarySlot_mem _ (false,some k))).1 2) x j
  calc
    vectorSource r j s x = (∑ k, (z.metric units p x)⁻¹ j k * (z.pi x * partialD z.phi k x)) / 2 -
        ∑ k, ∑ l, gamma3 (z.metric units p) x j k l * z.momentum units p x k l := by
      change _ = (∑ k, (r.metric s x)⁻¹ j k *
        (velocity (r.free s) sc x * partialD (position (r.free s) sc) k x)) / 2 -
        ∑ k, ∑ l, gamma3 (r.metric s) x j k l * r.momentum s x k l
      simp only [vectorSource, gammaJet_eq, div_eq_mul_inv]
      rw [mul_comm (2 : ℝ)⁻¹]
    _ = ∑ k, entryD (z.momentum units p) k j k x := hAdm.symm
    _ = _ := hdiv

private theorem vector_source_price (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ}
    (hm : 6 ≤ m) (j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r => vectorSource r j) := by
  let I := SelectedScalarDirection A K C
  let B : MatrixRay I := fun r s x => (r.metric s x)⁻¹
  let D : MetricJetRay I := fun r s x k => matD (r.metric s) k x
  let P : MatrixRay I := fun r s x => r.momentum s x
  have hN : ∀ r : I, 0 ≤ weight m r := weight_nonneg m
  have hB (i k : Axis) : CoefficientRay m (weight m) (fun r s x => B r s x i k) :=
    metric_inverse_ray hK hC hm i k
  have hP (i k : Axis) : RateRay m (weight m) (fun r s x => P r s x i k) :=
    momentum_ray hK hC hm i k
  have hD (l i k : Axis) : RateRay m (weight m) (fun r s x => D r s x l i k) :=
    metric_gradient_ray hK hC hm l i k
  have hq : RateRay m (weight m) (fun (r : I) s => velocity (r.free s) sc) :=
    free_scalar_profile_ray hK m none
  have ha (k : Axis) : RateRay m (weight m) (fun (r : I) s => partialD (position (r.free s) sc) k) :=
    free_scalar_profile_ray hK m (some k)
  have hc := (RateRay.fun_sum Finset.univ fun k _ =>
    (hB j k).mul_rate hN (hq.mul hN (ha k))).scale (2 : ℝ)⁻¹
  have hΓ := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    (radial_christoffel_rate_price (B := B) (D := D) hN hB hD j k l).mul hN (hP k l)
  exact hc.sub hΓ

theorem vector_source_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => vectorLap (Energy.potentials (r.aux s)).Y j) :=
  (vector_source_price hK hC hm j).eventuallyEq fun r x =>
    (r.stationary hK).2.mono fun _ hs => vector_source_eq r hs x j

theorem selected_scalar_lap_price (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ}
    (hm : 6 ≤ m) (b : Bool) :
    ∃ B ≥ 0, ∀ r : SelectedScalarDirection A K C,
      RateJets m (B * weight m r) (grad2 (auxiliarySlot (nativeAuxiliaryIncrement r.v) (b,none))) := by
  have h := scalar_source_rays (A := A) (C := C) hK hC hm
  have hDer (r : SelectedScalarDirection A K C) (x : Space3) :
      HasDerivAt (fun s => grad2 (auxiliarySlot (r.aux s) (b,none)) x)
        (grad2 (auxiliarySlot (nativeAuxiliaryIncrement r.v) (b,none)) x) 0 :=
    radial_hasDerivAt_grad2 x (fun i => r.jet (b,none) [i,i] (by simp) x)
  cases b
  · exact rate_derivative h.1 hDer
  · refine rate_derivative (h.2.eventuallyEq fun r x => .of_forall fun s => ?_) hDer
    simp only [grad2]
    apply Finset.sum_congr rfl
    intro i _
    have he : partialD (r.lapse s) i = partialD (auxiliarySlot (r.aux s) (true,none)) i := by
      funext y
      change partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) i y = _
      simp only [partialD, fderiv_const_add]
    rw [he]

theorem selected_vector_lap_price (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ}
    (hm : 6 ≤ m) (j : Axis) :
    ∃ B ≥ 0, ∀ r : SelectedScalarDirection A K C,
      RateJets m (B * weight m r) (vectorLap (nativeAuxiliaryIncrement r.v).1.2 j) := by
  refine rate_derivative (vector_source_ray hK hC hm j) fun r x => ?_
  exact radial_hasDerivAt_vectorLap x (fun a k l => r.jet (false,some a) [k,l] (by simp) x)
    ((r.stationary hK).2.mono fun _ hs a =>
      (hs.regular _ (auxiliarySlot_mem _ (false,some a))).1 2)
    (fun a => continuation_selected_tangent_smooth A r.t r.w r.hw r.v
      (fun q x => r.jet q [] (by simp) x) (false,some a) 2) j

end QG.Scalar.Geometry.Dirichlet.HighScalar.NoLoss
