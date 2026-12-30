import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

/-! Newton kernel jets of the quadratic free energy on strong balls. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm weakNorm_nonneg weakPair_abs weakPair_self
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private theorem free_deriv : fderiv ℝ strongFree = trialWeakPhasePair :=
  funext fun x => (strongFree_hasFDerivAt x).fderiv

private theorem free_gradient : newtonGradient strongFree = id :=
  funext fun x => newton_gradient_eq (strongFree_hasFDerivAt x)

private theorem free_second : fderiv ℝ (fderiv ℝ strongFree) = fun _ => trialWeakPhasePair := by
  rw [free_deriv]
  exact funext fun _ => trialWeakPhasePair.fderiv

private theorem free_smooth : ContDiff ℝ ∞ strongFree := by
  have hfree : strongFree = fun z => (2 : ℝ)⁻¹ * trialWeakPhasePair z z := by
    funext z
    rw [strongFree_weakNorm, weakPair_self]
    ring
  rw [hfree]
  exact contDiff_const.mul (trialWeakPhasePair.contDiff.clm_apply contDiff_id)

private theorem linear_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {x : E} (hx : ‖x‖ ≤ 1) (L : E →L[ℝ] F) :
    NewtonJets k x L ‖L‖ := by
  refine ⟨L.contDiff, fun i _ => ?_⟩
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  | succ i =>
    have hL : fderiv ℝ (L : E → F) = fun _ => L := funext fun _ => L.fderiv
    rw [← norm_iteratedFDeriv_fderiv, hL]
    cases i with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ i => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using norm_nonneg L

private theorem zero_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {f : E → F} {M : ℝ} (hf : ContDiff ℝ ∞ f) (hM : ‖f x‖ ≤ M) :
    NewtonJets 0 x f M := by
  refine ⟨hf, fun i hi => ?_⟩
  rw [Nat.eq_zero_of_le_zero hi, norm_iteratedFDeriv_zero]
  exact hM

private def freePrice : ℝ := 2 + ‖trialWeakPhasePair‖ + ‖weakHilbert‖ ^ 2 + 2 * ‖weakHilbert‖

private theorem freePrice_two : 2 ≤ freePrice := by
  unfold freePrice
  linarith only [norm_nonneg trialWeakPhasePair, sq_nonneg ‖weakHilbert‖, norm_nonneg weakHilbert]

private theorem freePrice_pos : 0 < freePrice :=
  (by norm_num : (0 : ℝ) < 2).trans_le freePrice_two

private theorem freePrice_pair : ‖trialWeakPhasePair‖ ≤ freePrice := by
  unfold freePrice
  linarith only [sq_nonneg ‖weakHilbert‖, norm_nonneg weakHilbert]

private theorem free_value_bound {x : E} {t : ℝ} (hx : ‖x‖ ≤ t) :
    ‖strongFree x‖ ≤ freePrice * t ^ 2 := by
  rw [Real.norm_eq_abs, strongFree_weakNorm, abs_of_nonneg (sq_nonneg _)]
  have hweak : weakNorm x ≤ ‖weakHilbert‖ * t := (weakHilbert.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  calc
    _ ≤ (‖weakHilbert‖ * t) ^ 2 := pow_le_pow_left₀ (weakNorm_nonneg _) hweak _
    _ = ‖weakHilbert‖ ^ 2 * t ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      unfold freePrice
      linarith only [norm_nonneg trialWeakPhasePair, norm_nonneg weakHilbert]) (sq_nonneg _)

private theorem free_first_bound (x v : E) :
    ‖trialWeakPhasePair x v‖ ≤ (2 * ‖weakHilbert‖) * ‖x‖ * weakNorm v := by
  rw [Real.norm_eq_abs]
  refine (weakPair_abs x v).trans ?_
  have hweak : weakNorm x ≤ ‖weakHilbert‖ * ‖x‖ := weakHilbert.le_opNorm x
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hweak (weakNorm_nonneg v))
    (by norm_num : (0 : ℝ) ≤ 2)

private theorem freePrice_first : 2 * ‖weakHilbert‖ ≤ freePrice := by
  unfold freePrice
  linarith only [norm_nonneg trialWeakPhasePair, sq_nonneg ‖weakHilbert‖]

private theorem free_second_jets (k : ℕ) (x v w : E) :
    NewtonJets k x (fun z => fderiv ℝ (fderiv ℝ strongFree) z v w)
      (freePrice * weakNorm v * weakNorm w) := by
  rw [free_second]
  have hbound : ‖trialWeakPhasePair v w‖ ≤ freePrice * weakNorm v * weakNorm w := by
    rw [Real.norm_eq_abs]
    exact (weakPair_abs v w).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right freePrice_two
        (mul_nonneg (weakNorm_nonneg v) (weakNorm_nonneg w)))
  refine ⟨contDiff_const, fun i _ => ?_⟩
  cases i with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hbound
  | succ i =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact (norm_nonneg _).trans hbound

/-- A single positive constant bounds the free kernel jets at every order on
strong balls of radius at most one. -/
theorem newton_kernel_free :
    ∃ K > (0 : ℝ), ∀ (k : ℕ) {t : ℝ}, 0 < t → t ≤ 1 →
      ∀ x : E, ‖x‖ ≤ t → NewtonKernelJets k x strongFree K K K := by
  refine ⟨freePrice, freePrice_pos, ?_⟩
  intro k t _ ht x hx
  have hx₁ := hx.trans ht
  have hK : 1 ≤ freePrice := (by norm_num : (1 : ℝ) ≤ 2).trans freePrice_two
  refine ⟨?_, ⟨free_smooth, ?_⟩, ?_, ?_, free_second_jets k x, freePrice_pos.le⟩
  · rw [free_gradient]
    exact strongFree_hasFDerivAt x
  · intro i hi
    cases i with
    | zero =>
      simpa only [norm_iteratedFDeriv_zero, one_pow, mul_one] using free_value_bound hx₁
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv, free_deriv]
      exact ((linear_jets (k := k) hx₁ trialWeakPhasePair).bound i
        (Nat.le_of_succ_le hi)).trans freePrice_pair
  · rw [free_gradient]
    exact (linear_jets hx₁ (ContinuousLinearMap.id ℝ E)).mono
      (ContinuousLinearMap.norm_id_le.trans hK)
  · intro v
    rw [free_deriv]
    refine (linear_jets hx₁ (trialWeakPhasePair.flip v)).mono ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg freePrice_pos.le (weakNorm_nonneg v))
      fun z => ?_
    rw [ContinuousLinearMap.flip_apply, mul_right_comm freePrice]
    exact (free_first_bound z v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right freePrice_first (norm_nonneg z)) (weakNorm_nonneg v))

/-- At order zero the free energy has the quadratic value price and the
linear gradient price, with a uniform price for the weak Hessian. -/
theorem newton_kernel_free_zero :
    ∃ K > (0 : ℝ), ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ∀ x : E, ‖x‖ ≤ t → NewtonKernelJets 0 x strongFree (K * t ^ 2) (K * t) K := by
  refine ⟨freePrice, freePrice_pos, ?_⟩
  intro t ht _ x hx
  have hK : 1 ≤ freePrice := (by norm_num : (1 : ℝ) ≤ 2).trans freePrice_two
  refine ⟨?_, zero_jets free_smooth (free_value_bound hx), ?_, ?_,
    free_second_jets 0 x, freePrice_pos.le⟩
  · rw [free_gradient]
    exact strongFree_hasFDerivAt x
  · rw [free_gradient]
    apply zero_jets contDiff_id
    exact hx.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK ht.le)
  · intro v
    rw [free_deriv]
    apply zero_jets (trialWeakPhasePair.flip v).contDiff
    exact (free_first_bound x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul freePrice_first hx (norm_nonneg _) freePrice_pos.le) (weakNorm_nonneg v))

end QG.Scalar.Laboratory
