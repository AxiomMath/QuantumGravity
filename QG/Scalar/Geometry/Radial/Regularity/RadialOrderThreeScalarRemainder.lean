import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeScalarCoefficients
import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarGeneratorRates

/-! The lower-order scalar terms on the literal selected ADM ray. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Scalar.Geometry.Dirichlet.HighScalar (RateRay RateJets BaseRate)

open private gen_phi_gradient gen_pi_split from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem scalar_profile_gradient_base (hK : IsCompact K) {m : ℕ} (q : Option Axis) (k : Axis) :
    BaseRate m (fun (r : SelectedScalarDirection A K C) s => partialD (sliceProfile (r.free s) q) k) :=
  BaseRate.of_rate (HighScalar.free_scalar_profile_ray hK m q [k] (by simp))

theorem gen_scalar_config_remainder (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (k : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      partialD (fun y => (r.gen s y).phi) k x -
        r.scalarTimeCoeff 0 x * partialD (velocity (r.free s) sc) k x -
        ∑ i, r.shift 0 i x * partialD (partialD (position (r.free s) sc) k) i x) := by
  have h1 := (time_coeff_gradient_ray (A := A) hK hC hm k).mul (weight_nonneg m) (free_scalar_profile_ray hK m none)
  have h2 := (time_coeff_ray (A := A) hK hC hm).sub_base_mul (weight_nonneg m)
    (scalar_profile_gradient_base hK none k)
    (fun r x => (r.free_velocity_word sc [k] x).differentiableAt)
  have h3 (i : Axis) := (aux_gradient_ray (A := A) hK hC hm (true,some i) k).mul (weight_nonneg m)
    (free_scalar_profile_ray hK m (some i))
  have h4 (i : Axis) := (aux_value_ray (A := A) hK hC hm (true,some i)).sub_base_mul (weight_nonneg m)
    (scalar_profile_gradient_base hK (some i) k)
    (fun r x => (r.free_position_word sc [k,i] x).differentiableAt)
  refine ((h1.add h2).add (RateRay.fun_sum Finset.univ (fun i _ => (h3 i).add (h4 i)))).eventuallyEq
    fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  rw [gen_phi_gradient r hs]
  simp only [Pi.add_apply, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, SelectedScalarDirection.shift, sliceProfile]
  simp_rw [congrFun (partialD_comm (position_smooth_order (r.free_smooth s) sc 2) k _) x]
  ring

theorem gen_scalar_momentum_remainder (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      (r.gen s x).pi -
        ∑ i, ((∑ j, r.scalarFluxCoeff 0 i j x * partialD (partialD (position (r.free s) sc) j) i x) +
          r.shift 0 i x * partialD (velocity (r.free s) sc) i x)) := by
  have h1 (i j : Axis) := (flux_coeff_gradient_ray (A := A) hK hC hm i i j).mul (weight_nonneg m)
    (free_scalar_profile_ray hK m (some j))
  have h2 (i j : Axis) := (flux_coeff_ray (A := A) hK hC hm i j).sub_base_mul (weight_nonneg m)
    (scalar_profile_gradient_base hK (some j) i)
    (fun r x => (r.free_position_word sc [i,j] x).differentiableAt)
  have h3 (i : Axis) := (aux_gradient_ray (A := A) hK hC hm (true,some i) i).mul (weight_nonneg m)
    (free_scalar_profile_ray hK m none)
  have h4 (i : Axis) := (aux_value_ray (A := A) hK hC hm (true,some i)).sub_base_mul (weight_nonneg m)
    (scalar_profile_gradient_base hK none i)
    (fun r x => (r.free_velocity_word sc [i] x).differentiableAt)
  have hh := RateRay.fun_sum Finset.univ (fun i _ =>
    ((RateRay.fun_sum Finset.univ (fun j _ => (h1 i j).add (h2 i j))).add (h3 i)).add (h4 i))
  refine hh.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  rw [gen_pi_split r hs]
  simp only [Pi.add_apply, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, SelectedScalarDirection.shift, sliceProfile]
  ring

theorem gen_scalar_config_priced (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (k : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ d : SelectedScalarDirection A K C → Function3, ∀ r,
      RateJets m (B * weight m r) (d r) ∧ ∀ x,
      HasDerivAt (fun s => partialD (fun y => (r.gen s y).phi) k x)
        (d r x + radialPrincipalWeight A r.t x sc none *
          partialD (velocity r.w sc) k x +
          ∑ i, (A.a r.t).2.2 i x * partialD (partialD (position r.w sc) k) i x) 0 := by
  obtain ⟨B,hB,d,hd⟩ := gen_scalar_config_remainder (A := A) hK hC hm k
  refine ⟨B,hB,d,fun r => ⟨(hd r).2.2.2,fun x => ?_⟩⟩
  have hV := (r.free_velocity_word sc [k] x).const_mul (r.scalarTimeCoeff 0 x)
  have hQ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (r.free_position_word sc [i,k] x).const_mul (r.shift 0 i x)
  have he (i : Axis) : r.shift 0 i x = (A.a r.t).2.2 i x :=
    congrArg (fun a : Aux => a.2.2 i x) (r.stationary hK).1
  have h := (((hd r).1 x).add hV).add hQ
  simp only [spatialDerivative, List.foldr_cons, List.foldr_nil, r.time_coeff_zero hK,
    he] at h
  apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply]
  ring

theorem gen_scalar_momentum_priced (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    ∃ B ≥ (0 : ℝ), ∃ d : SelectedScalarDirection A K C → Function3, ∀ r,
      RateJets m (B * weight m r) (d r) ∧ ∀ x,
      HasDerivAt (fun s => (r.gen s x).pi)
        (d r x + ∑ i, (radialPrincipalWeight A r.t x sc (some i) *
          partialD (partialD (position r.w sc) i) i x +
          (A.a r.t).2.2 i x * partialD (velocity r.w sc) i x)) 0 := by
  obtain ⟨B,hB,d,hd⟩ := gen_scalar_momentum_remainder (A := A) hK hC hm
  refine ⟨B,hB,d,fun r => ⟨(hd r).2.2.2,fun x => ?_⟩⟩
  have hp := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (r.free_position_word sc [i,j] x).const_mul (r.scalarFluxCoeff 0 i j x)).add
    ((r.free_velocity_word sc [i] x).const_mul (r.shift 0 i x))
  have he (i : Axis) : r.shift 0 i x = (A.a r.t).2.2 i x :=
    congrArg (fun a : Aux => a.2.2 i x) (r.stationary hK).1
  have h := ((hd r).1 x).add hp
  simp only [spatialDerivative, List.foldr_cons, List.foldr_nil, r.flux_coeff_zero hK, he] at h
  have hs (i : Axis) (s : ℝ) :
      (∑ j, radialPrincipalWeight A r.t x sc (some i) * kr i j *
        partialD (partialD (position (r.free s) sc) j) i x) =
      radialPrincipalWeight A r.t x sc (some i) *
        partialD (partialD (position (r.free s) sc) i) i x := by
    simp [kr, mul_ite]
  have hdia (i : Axis) :
      (∑ j, radialPrincipalWeight A r.t x sc (some i) * kr i j *
        partialD (partialD (position r.w sc) j) i x) =
      radialPrincipalWeight A r.t x sc (some i) *
        partialD (partialD (position r.w sc) i) i x := by
    simp [kr, mul_ite]
  simp only [hs, hdia] at h
  apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply]
  ring


end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
