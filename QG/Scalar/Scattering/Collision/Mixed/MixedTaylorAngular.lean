import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentShift
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The angular ends of the modified path need only one incident mass.
A compact cutoff in the increment gives a bounded smooth log profile
with exactly the same values near the evaluation point. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Scattering

/-- Leibniz's rule for the real exponential weights on the measured
angular space, or on a scalar log profile. -/
theorem norm_iteratedDeriv_exp_smul_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {k : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ k f s)
    {x : ℝ} (hx : x ∈ s) (a : ℝ) {D : ℝ}
    (hD : ∀ i ≤ k, ‖iteratedDeriv i f x‖ ≤ D) :
    ‖iteratedDeriv k (fun t => Real.exp (a*t) • f t) x‖ ≤
      (|a|+1)^k * Real.exp (a*x) * D := by
  have hE : ContDiffOn ℝ k (fun t => Real.exp (a*t)) s := by fun_prop
  have h := norm_iteratedFDerivWithin_smul_le hE hf hs.uniqueDiffOn hx
    (le_refl (k : WithTop ℕ∞)) (n := k)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hx,norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans ?_
  rw [add_pow,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [show iteratedDeriv i (fun t => Real.exp (a*t)) x = a^i * Real.exp (a*x) from
    congrFun (iteratedDeriv_exp_const_mul i _) _,norm_mul,norm_pow,Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_nonneg _),one_pow,mul_one]
  apply (mul_le_mul_of_nonneg_left (hD _ (Nat.sub_le _ _)) (by positivity)).trans_eq
  ring

theorem mixedLogLift_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => mixedLogLift f (Real.exp x)) := by
  simp_rw [mixedLogLift_exp]
  fun_prop

theorem mixedLogLift_jets {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i ≤ k, ∀ y, ‖iteratedDeriv i f y‖ ≤ D) :
    ∀ i ≤ k, ∀ y,
      ‖iteratedDeriv i (fun z => mixedLogLift f (Real.exp z)) y‖ ≤
        ((5/2 : ℝ)^k * D) * Real.exp ((3/2 : ℝ)*y) ∧
      ‖iteratedDeriv i (fun z => Real.exp z * mixedLogLift f (Real.exp z)) y‖ ≤
        ((7/2 : ℝ)^k * D) * Real.exp ((5/2 : ℝ)*y) := by
  intro i hi y
  have hle (a : ℝ) (ha : 0 ≤ a) :
      ‖iteratedDeriv i (fun t => Real.exp (a*t) * f t) y‖ ≤
        ((a+1)^k * D) * Real.exp (a*y) := by
    refine (norm_iteratedDeriv_exp_smul_on isOpen_univ
      (contDiff_infty.mp hf i).contDiffOn (mem_univ y) a
      (fun j hj => h _ (hj.trans hi) y)).trans ?_
    rw [abs_of_nonneg ha,mul_right_comm]
    gcongr
    linarith
  simp_rw [mixedLogLift_exp, ← mul_assoc, ← Real.exp_add,show ∀ t : ℝ,
    t + 3 / 2 * t = 5 / 2 * t from fun t => by ring]
  constructor
  · convert hle (3/2) (by norm_num) using 3
    norm_num
  · convert hle (5/2) (by norm_num) using 3
    norm_num

private def incrementCut : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

private def incrementBasis (i : ℕ) (s : ℝ) : ℝ :=
  incrementCut s * (s^i / (i.factorial : ℝ))

private theorem incrementBasis_smooth (i : ℕ) : ContDiff ℝ ∞ (incrementBasis i) :=
  incrementCut.contDiff.mul (by fun_prop)

private theorem incrementBasis_bound (i m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k ≤ m, ∀ y, ‖iteratedDeriv k (incrementBasis i) y‖ ≤ C := by
  have hc : HasCompactSupport (incrementBasis i) :=
    HasCompactSupport.mul_right (f' := fun s => s^i / (i.factorial : ℝ)) incrementCut.hasCompactSupport
  obtain ⟨C,hC,h⟩ := hc.exists_bound_iteratedFDeriv (incrementBasis_smooth i) m
  exact ⟨C,hC,fun k hk y => by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h k hk y⟩

variable {T : ℝ}

/-- The compact angular representative has a uniform price on every
log interval as its centre moves to minus infinity. -/
def mixedTaylorAngular (r : MixedAdjustmentTrial T) (j : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range j,
    iteratedDeriv i (mixedAdjustmentLogProfile r) x * incrementBasis i (y-x)

theorem mixedTaylorAngular_smooth (r : MixedAdjustmentTrial T) (j : ℕ) (x : ℝ) :
    ContDiff ℝ ∞ (mixedTaylorAngular r j x) := by
  unfold mixedTaylorAngular
  exact ContDiff.sum fun i _ =>
    contDiff_const.mul ((incrementBasis_smooth i).comp (contDiff_id.sub contDiff_const))

theorem mixedTaylorAngular_bound (j m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {T : ℝ} (r : MixedAdjustmentTrial T) {D : ℝ}, 0 ≤ D → ∀ x,
    (∀ i < j, ‖iteratedDeriv i (mixedAdjustmentLogProfile r) x‖ ≤ D) →
    ∀ k ≤ m, ∀ y, ‖iteratedDeriv k (mixedTaylorAngular r j x) y‖ ≤ D*C := by
  choose Z hZ hB using fun i => incrementBasis_bound i m
  refine ⟨∑ i ∈ Finset.range j, Z i, Finset.sum_nonneg (fun i _ => hZ i),?_⟩
  intro T r D hD x hX k hk y
  let f (i : ℕ) (t : ℝ) :=
    iteratedDeriv i (mixedAdjustmentLogProfile r) x * incrementBasis i (t-x)
  have hf (i : ℕ) : ContDiffAt ℝ k (f i) y := by
    exact (contDiff_const.mul ((contDiff_infty.mp (incrementBasis_smooth i) k).comp
      (contDiff_id.sub contDiff_const))).contDiffAt
  change ‖iteratedDeriv k (fun t => ∑ i ∈ Finset.range j, f i t) y‖ ≤ _
  rw [iteratedDeriv_fun_sum (fun i _ => hf i), Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  dsimp only [f]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const, norm_mul]
  exact mul_le_mul (hX i (Finset.mem_range.mp hi)) (hB i k hk _) (norm_nonneg _) hD

theorem mixedTaylorAngular_eq (r : MixedAdjustmentTrial T) (j : ℕ) (x : ℝ) :
    ∀ᶠ h in 𝓝 (0 : ℝ),
      mixedTaylorAngular r j x (x+h) = mixedAdjustmentTaylorLog r j h x ∧
      mixedLogLift (mixedTaylorAngular r j x) (Real.exp (x+h)) =
        mixedAdjustmentShift r j h (Real.exp (x+h)) := by
  filter_upwards [incrementCut.eventuallyEq_one] with h hh
  have he : mixedTaylorAngular r j x (x+h) = mixedAdjustmentTaylorLog r j h x := by
    unfold mixedTaylorAngular mixedAdjustmentTaylorLog
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [incrementBasis, add_sub_cancel_left, hh, Pi.one_apply, mul_one, mul_comm]
  exact ⟨he,by simp only [mixedLogLift_exp, he, mixedAdjustmentShift, add_sub_cancel_right]⟩

end QG.Scalar.Scattering
