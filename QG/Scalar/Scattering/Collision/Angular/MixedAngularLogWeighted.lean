import QG.Scalar.Scattering.Collision.Angular.MixedAngularCapMeasure
import QG.Scalar.Scattering.Collision.Angular.MixedAngularLogMeasured

/-! The uniform weighted L² bound has no logarithmic loss. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private angularJetCaps measurableSet_angularJetCaps angularPhase_movingCaps_le from
  QG.Scalar.Scattering.Collision.Angular.MixedAngularCapMeasure
open private edgeLong_le_pow from QG.Scalar.Scattering.Collision.Angular.AngularEdgeMeasure
open private norm_sq_L2_eq_integral from QG.Scalar.Scattering.Collision.Angular.MixedDeflectionVariable

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

/-- The exact isolated generator jets in the deflection-weighted angular
Hilbert space are uniformly linear in the positive mass parameter. The
losses in the weighted pointwise estimate are absorbed by the cap area. -/
theorem exists_orderedSG_exp_logJet_weighted_linear
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ N ≥ (0 : ℝ), ∀ x, Real.exp x ≤ a →
      let J := fun v u i j => iteratedDeriv k (fun y => orderedSG c A (Real.exp y) v u i j) x
      let V := fun z : AngularIndex × AngularIndex =>
        physicalMixedDeflectionWeight z * (Complex.I * J z.1.1 z.2.1 z.1.2 z.2.2)
      ∃ hV : MemLp V 2 (angularPhase.prod angularPhase),
        ‖hV.toLp V‖ ≤ N * Real.exp x := by
  obtain ⟨a₀,ha₀,_,_,W,hW,h⟩ := exists_orderedSG_exp_logJet_measured A c hCharge k
  obtain ⟨U,hU,hOutside⟩ := exists_orderedSG_exp_logJet_weight_outside_caps A c hCharge k
  let a := min a₀ (min (A.edge/4) (Real.exp (-1)))
  have ha : a ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min ha₀.1 (lt_min (div_pos A.small.2.1 (by norm_num)) (Real.exp_pos _)),
      (min_le_left _ _).trans ha₀.2⟩
  let μ := angularPhase.prod angularPhase
  let M := μ.real univ
  let K : ℝ := 2^k * k.factorial * Real.sqrt (2 * Real.exp 1)
  let Q := M * (U^2 + 576*W^2*K^2)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := by unfold K; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨a,ha,Real.sqrt Q,Real.sqrt_nonneg _,fun x hx => ?_⟩
  let t := Real.exp x
  have ht : 0 < t := Real.exp_pos x
  have ht₁ : t ≤ 1 := hx.trans ha.2
  have htE : t < A.edge/2 := (hx.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
    (by linarith [A.small.2.1])
  have htExp : t ≤ Real.exp (-(1 : ℕ)) := by
    norm_num
    exact hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨⟨_,hcontrol⟩,hV,_⟩ := h x (hx.trans (min_le_left _ _))
  let J := fun v u i j => iteratedDeriv k (fun y => orderedSG c A (Real.exp y) v u i j) x
  let V := fun z : AngularIndex × AngularIndex =>
    physicalMixedDeflectionWeight z * (Complex.I * J z.1.1 z.2.1 z.1.2 z.2.2)
  change ∃ hV : MemLp V 2 μ, ‖hV.toLp V‖ ≤ Real.sqrt Q * t
  refine ⟨hV,?_⟩
  let S := angularJetCaps (2 * edgeLong t)
  have hS : MeasurableSet S := measurableSet_angularJetCaps _
  have hcaps : μ.real S ≤ 576 * t * M := by
    have hEdge : edgeLong t ≤ t := by simpa only [pow_one] using edgeLong_le_pow 1 ht htExp
    calc
      _ ≤ 288 * (2*edgeLong t) * M := angularPhase_movingCaps_le (by positivity [edgeLong_pos t])
      _ ≤ 288 * (2*t) * M := by gcongr
      _ = _ := by ring
  have hlog : |x| ≤ Real.log (2/t) := by
    have hx₀ : x ≤ 0 := Real.exp_le_one_iff.mp ht₁
    rw [abs_of_nonpos hx₀, Real.log_div two_ne_zero ht.ne', show Real.log t = x from Real.log_exp x]
    linarith [Real.log_nonneg one_le_two]
  have hK' : Real.sqrt t * (1+|x|)^k ≤ K := by
    apply le_trans _ (sqrt_mul_one_add_log_two_div_pow_le ⟨ht,ht₁⟩ k)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl hlog) _) (Real.sqrt_nonneg _)
  have hKsq : t * ((1+|x|)^k)^2 ≤ K^2 := by
    have hh := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) hK' 2
    simpa only [mul_pow, Real.sq_sqrt ht.le] using hh
  have hvnorm (z : AngularIndex × AngularIndex) :
      ‖V z‖ = (1-⟪z.1.1.val,z.2.1.val⟫_ℝ) * ‖J z.1.1 z.2.1 z.1.2 z.2.2‖ := by
    unfold V
    rw [physicalMixedDeflectionWeight, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (angularWeight_bounds z.1.1 z.2.1).1, norm_mul, Complex.norm_I, one_mul]
  let L := hV.toLp V
  let B := W * (t * (1+|x|)^k)
  have hB : 0 ≤ B := by unfold B; positivity
  let G (z : AngularIndex × AngularIndex) := (U*t)^2 + S.indicator (fun _ => B^2) z
  have hG₀ : Integrable (fun _ : AngularIndex × AngularIndex => (U*t)^2) μ := integrable_const _
  have hG₁ : Integrable (S.indicator (fun _ => B^2)) μ := (integrable_const _).indicator hS
  have hG : Integrable G μ := hG₀.add hG₁
  have hDom : ∀ᵐ z ∂μ, ‖L z‖^2 ≤ G z := by
    filter_upwards [hV.coeFn_toLp] with z hz
    change L z = V z at hz
    rw [hz,hvnorm]
    by_cases hzS : z ∈ S
    · have hc := hcontrol.weight z.1.1 z.2.1 z.1.2 z.2.2
      change _ ≤ B at hc
      have hsq := pow_le_pow_left₀ (mul_nonneg (angularWeight_bounds z.1.1 z.2.1).1 (norm_nonneg _)) hc 2
      exact hsq.trans (by simp [G, hzS, sq_nonneg])
    · have hd : 2 * edgeLong t < pairFraction z.2.1 z.1.1 := lt_of_not_ge hzS
      have hc := hOutside x htE ht₁ z.1.1 z.2.1 z.1.2 z.2.2 hd
      have hsq := pow_le_pow_left₀ (mul_nonneg (angularWeight_bounds z.1.1 z.2.1).1 (norm_nonneg _)) hc 2
      simpa only [G, indicator_of_notMem hzS, add_zero] using hsq
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ht.le)).mp
  rw [mul_pow, Real.sq_sqrt hQ, norm_sq_L2_eq_integral]
  calc
    _ ≤ ∫ z, G z ∂μ :=
      integral_mono_ae ((Lp.memLp L).integrable_norm_pow (by decide : 2 ≠ 0)) hG hDom
    _ = M * (U*t)^2 + μ.real S * B^2 := by
      unfold G M
      rw [integral_add hG₀ hG₁, integral_const,
        integral_indicator_const _ hS, smul_eq_mul, smul_eq_mul]
    _ ≤ M * (U*t)^2 + (576*t*M) * B^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hcaps (sq_nonneg _))
    _ = M * (U*t)^2 + (576*M*W^2*t^2) * (t * ((1+|x|)^k)^2) := by unfold B; ring
    _ ≤ M * (U*t)^2 + (576*M*W^2*t^2) * K^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hKsq (by positivity))
    _ = _ := by unfold Q; ring

end QG.Scalar.Scattering
