import QG.Scalar.Measurements.Survey.Apparatus.PilotSixArmAllowance
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Exact normalized variation of the signed rim pulse and its unsigned offset. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ContDiff Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The registered rim pulse is a fixed signed train of smooth positive
unit-integral pieces on the open unit interval. -/
structure RimBumpTrain (h₀ : ℝ → ℝ) where
  size : ℕ
  bump : Fin size → ℝ → ℝ
  weight : Fin size → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (bump j)
  nonneg : ∀ j t, 0 ≤ bump j t
  integral_eq_one : ∀ j, (∫ t in (0 : ℝ)..1, bump j t) = 1
  support_subset : ∀ j, tsupport (bump j) ⊆ Ioo 0 1
  disjoint_support : Pairwise (fun j k => Disjoint (tsupport (bump j)) (tsupport (bump k)))
  pulse_eq : h₀ = fun t => ∑ j, weight j * bump j t

namespace RimBumpTrain

variable {h₀ : ℝ → ℝ} (train : RimBumpTrain h₀)

/-- The unit-time variation of one positive bump. -/
def pieceVariation (j : Fin train.size) : ℝ :=
  ∫ t in (0 : ℝ)..1, |deriv (train.bump j) t|

/-- The same scalar coefficient multiplies each positive bump. -/
def offsetProfile (k : ℝ) : ℝ → ℝ := fun t => k * ∑ j, train.bump j t

theorem offsetProfile_smooth (k : ℝ) : ContDiff ℝ 1 (train.offsetProfile k) :=
  contDiff_const.mul (ContDiff.sum fun j _ => (train.smooth j).of_le (by simp))

theorem offsetProfile_support (k : ℝ) : tsupport (train.offsetProfile k) ⊆ Ioo 0 1 := by
  have hSubset : Function.support (train.offsetProfile k) ⊆ ⋃ j, tsupport (train.bump j) := by
    intro t ht
    by_contra hu
    apply ht
    have hz (j : Fin train.size) : train.bump j t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hj => hu (mem_iUnion.mpr ⟨j, hj⟩))
    simp [offsetProfile, hz]
  exact (closure_minimal hSubset (isClosed_iUnion_of_finite fun _ => isClosed_closure)).trans
    (iUnion_subset fun j => train.support_subset j)

/-- Disjoint supports give an additive variation formula for the norm of
the derivative with any fixed real normed-space coefficients. -/
theorem variation_smul_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin train.size → E) :
    (∫ t in (0 : ℝ)..1, ‖deriv (fun s => ∑ j, train.bump j s • v j) t‖) =
      ∑ j, ‖v j‖ * train.pieceVariation j := by
  have hPoint (t : ℝ) :
      ‖deriv (fun s => ∑ j, train.bump j s • v j) t‖ =
        ∑ j, ‖v j‖ * |deriv (train.bump j) t| := by
    have hd (j : Fin train.size) : DifferentiableAt ℝ (train.bump j) t :=
      (train.smooth j).differentiable (by simp) t
    have hDeriv : HasDerivAt (fun s => ∑ j, train.bump j s • v j)
        (∑ j, deriv (train.bump j) t • v j) t :=
      HasDerivAt.fun_sum fun j _ => (hd j).hasDerivAt.smul_const (v j)
    rw [hDeriv.deriv]
    by_cases hm : ∃ j, t ∈ tsupport (train.bump j)
    · obtain ⟨j, hj⟩ := hm
      have hz (l : Fin train.size) (hl : l ≠ j) : deriv (train.bump l) t = 0 :=
        deriv_of_notMem_tsupport fun ht =>
          Set.disjoint_left.mp (train.disjoint_support hl) ht hj
      have hSum : (∑ l, deriv (train.bump l) t • v l) = deriv (train.bump j) t • v j :=
        Finset.sum_eq_single j (fun l _ hl => by simp [hz l hl]) (by simp)
      have hNorm : (∑ l, ‖v l‖ * |deriv (train.bump l) t|) =
          ‖v j‖ * |deriv (train.bump j) t| :=
        Finset.sum_eq_single j (fun l _ hl => by simp [hz l hl]) (by simp)
      rw [hSum, hNorm, norm_smul, Real.norm_eq_abs, mul_comm]
    · have hz (j : Fin train.size) : deriv (train.bump j) t = 0 :=
        deriv_of_notMem_tsupport fun ht => hm ⟨j, ht⟩
      simp [hz]
  simp_rw [hPoint]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, pieceVariation]
  · intro j _
    have hSmooth : ContDiff ℝ 1 (train.bump j) := (train.smooth j).of_le (by simp)
    have hc : Continuous (deriv (train.bump j)) := (hSmooth.deriv' (n := 0)).continuous
    exact (continuous_const.mul hc.abs).intervalIntegrable _ _

/-- Exact normalized scalar offset variation. -/
theorem offsetProfile_variation (k : ℝ) :
    (∫ t in (0 : ℝ)..1, |deriv (train.offsetProfile k) t|) =
      |k| * ∑ j, train.pieceVariation j := by
  have hFun : (fun t => ∑ j : Fin train.size, train.bump j t • k) = train.offsetProfile k := by
    funext t
    simp only [smul_eq_mul, offsetProfile, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simpa only [hFun, Real.norm_eq_abs, Finset.mul_sum] using train.variation_smul_sum (fun _ => k)

/-- Exact normalized signed pulse variation. -/
theorem pulse_variation :
    (∫ t in (0 : ℝ)..1, |deriv h₀ t|) = ∑ j, |train.weight j| * train.pieceVariation j := by
  have hFun : (fun t => ∑ j, train.bump j t • train.weight j) = h₀ := by
    calc
      _ = (fun t => ∑ j, train.weight j * train.bump j t) := by
        funext t
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = h₀ := train.pulse_eq.symm
  simpa only [hFun, Real.norm_eq_abs] using train.variation_smul_sum train.weight

end RimBumpTrain

end QG.Scalar.Laboratory.NativePilotAdmission
