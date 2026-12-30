import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedFreeInputs

/-! The second metric jet in the differentiated scalar source enters only
through its bounded radial value and a pointwise ray derivative. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private radial_word_add radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private CoefficientRay.word_const from QG.Scalar.Geometry.Radial.Evolution.RadialScalarRayPrices
open private scalarOnly_tensor_fields from QG.Canonical.RadialFields

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {N : ι → ℝ}

theorem BaseRate.atZero {f g : ScalarRay ι} (hf : BaseRate f) (he : ∀ a, f a 0 = g a 0) :
    BaseRate g := by
  obtain ⟨B,hB,h⟩ := hf
  exact ⟨B,hB,fun a => he a ▸ h a⟩

theorem BaseRate.mul_coefficient {f g : ScalarRay ι} (hf : BaseRate f)
    (hg : CoefficientRay N g) : BaseRate (fun a s x => g a s x * f a s x) := by
  obtain ⟨B,hB,h⟩ := hf
  obtain ⟨C,hC,_,k⟩ := hg
  refine ⟨64 * (C * B), by positivity, fun a => ⟨?_, ?_⟩⟩
  · exact (k a).2.1.mul (h a).1 hC hB
  · exact (k a).2.1.mul_rate (h a).2 hC hB

theorem BaseRate.fun_sum {κ : Type*} (S : Finset κ) {f : κ → ScalarRay ι}
    (hf : ∀ k ∈ S, BaseRate (f k)) : BaseRate (fun a s x => ∑ k ∈ S, f k a s x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (RateRay.zero (N := fun _ : ι => 0)).base
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem radial_ricci_base {B : MatrixRay ι} {D : MetricJetRay ι} {F : SecondConnectionRay ι}
    (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay N (fun a s x => B a s x i j))
    (hD : ∀ k i j, RateRay N (fun a s x => D a s x k i j))
    (hF : ∀ k a i j, BaseRate (fun t s x => F t s x k a i j)) (i j : Axis) :
    BaseRate (fun a s x =>
      radialRicciSecond (B a s x) (F a s x) i j + radialRicciFirst (B a s x) (D a s x) i j) := by
  have hS : BaseRate (fun a s x => radialRicciSecond (B a s x) (F a s x) i j) :=
    BaseRate.fun_sum Finset.univ fun k _ => BaseRate.fun_sum Finset.univ fun a _ =>
      ((hF k a i j).sub (hF j a i k)).mul_coefficient (hB k a)
  exact hS.add (radial_ricci_first_price hN hB hD i j).base

theorem radial_ricci_ray_derivative {B : MatrixRay ι} {D : MetricJetRay ι} {F : SecondConnectionRay ι}
    (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay N (fun a s x => B a s x i j))
    (hD : ∀ k i j, RateRay N (fun a s x => D a s x k i j))
    (hFd : ∀ k m i j a x, DifferentiableAt ℝ (fun s => F a s x k m i j) 0)
    (i j : Axis) (a : ι) (x : Space3) : DifferentiableAt ℝ (fun s =>
      radialRicciSecond (B a s x) (F a s x) i j + radialRicciFirst (B a s x) (D a s x) i j) 0 := by
  obtain ⟨_, _, _, h⟩ := radial_ricci_first_price hN hB hD i j
  refine DifferentiableAt.add ?_ ((h a).1 x).differentiableAt
  exact DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun m _ => by
    obtain ⟨_,_,_,h⟩ := hB k m
    exact ((h a).1 x).differentiableAt.mul ((hFd k m i j a x).sub (hFd j m i k a x))

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

theorem metric_smooth_near (hK : IsCompact K) (r : SelectedScalarDirection A K C) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n, MatSmooth n (r.metric s) := by
  filter_upwards [(r.stationary hK).2] with s hs n i j
  exact ((contDiff_const.add ((hs.regular _ (auxiliarySlot_mem _ (false,none))).1 n)).mul
    contDiff_const).add (contDiff_const.mul (position_smooth_order (r.free_smooth s) (tt i j) n))

theorem metric_word_of_pos (r : SelectedScalarDirection A K C) (s : ℝ) (l : List Axis)
    (hl : 0 < l.length) (hu : ∀ n : ℕ, ContDiff ℝ n (r.conformal s)) (i j : Axis) :
    spatialDerivative (fun x => r.metric s x i j) l =
      kr i j • spatialDerivative (r.conformal s) l +
        units.kappa • spatialDerivative (position (r.free s) (tt i j)) l := by
  have h : (fun x => r.metric s x i j) =
      kr i j • ((fun _ : Space3 => (1 : ℝ)) + r.conformal s) +
        units.kappa • position (r.free s) (tt i j) := by
    funext x
    change (1 + r.conformal s x) * kr i j + units.kappa * position (r.free s) (tt i j) x =
      kr i j * (1 + r.conformal s x) + units.kappa * position (r.free s) (tt i j) x
    ring
  have hU : ∀ n : ℕ, ContDiff ℝ n
      (kr i j • ((fun _ : Space3 => (1 : ℝ)) + r.conformal s)) :=
    fun n => (contDiff_const.add (hu n)).const_smul (kr i j)
  have hQ : ∀ n : ℕ, ContDiff ℝ n
      (units.kappa • position (r.free s) (tt i j)) :=
    fun n => (position_smooth_order (r.free_smooth s) _ n).const_smul units.kappa
  rw [h, radial_word_add hU hQ, radial_word_scale, radial_word_scale, radial_word_add]
  · cases l with
    | nil => simp at hl
    | cons i l => rw [CoefficientRay.word_const, zero_add]
  · exact fun _ => contDiff_const
  · exact hu

theorem metric_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) (k i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x => matD (r.metric s) k x i j) := by
  have h := ((aux_gradient_ray (A := A) hK hC (false,none) k).scale (kr i j)).add
    ((free_gradient_ray (A := A) (C := C) hK (tt i j) k).scale units.kappa)
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  exact (congrFun (r.metric_word_of_pos s [k] (by simp)
    (hs.regular _ (auxiliarySlot_mem _ (false,none))).1 i j) x).symm

theorem metric_second_base (hK : IsCompact K) (k l i j : Axis) :
    BaseRate (fun (r : SelectedScalarDirection A K C) s =>
      spatialDerivative (fun x => r.metric s x i j) [k,l]) := by
  apply ((aux_hessian_base (A := A) (C := C) hK (false,none) k l).scale (kr i j)).atZero
  intro r
  have hz := (r.stationary hK).1
  have hu := ((A.lift r.t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ (false,none))).1
  have h := r.metric_word_of_pos 0 [k,l] (by simp) (by rwa [show r.conformal 0 =
    auxiliarySlot (A.a r.t) (false,none) from congrArg (fun a => auxiliarySlot a (false,none)) hz]) i j
  rw [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 i j).1,
    spatialDerivative_zero, smul_zero, add_zero] at h
  exact h.symm

theorem metric_second_deriv (hK : IsCompact K) (r : SelectedScalarDirection A K C) (k l i j : Axis)
    (x : Space3) : DifferentiableAt ℝ (fun s =>
      spatialDerivative (fun x => r.metric s x i j) [k,l] x) 0 := by
  have hu := (r.jet (false,none) [k,l] (by simp) x).const_mul (kr i j)
  have hq := (r.free_position_word (tt i j) [k,l] x).const_mul units.kappa
  apply (hu.add hq).differentiableAt.congr_of_eventuallyEq
  filter_upwards [(r.stationary hK).2] with s hs
  have h := congrFun (r.metric_word_of_pos s [k,l] (by simp)
    (hs.regular _ (auxiliarySlot_mem _ (false,none))).1 i j) x
  exact h

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
