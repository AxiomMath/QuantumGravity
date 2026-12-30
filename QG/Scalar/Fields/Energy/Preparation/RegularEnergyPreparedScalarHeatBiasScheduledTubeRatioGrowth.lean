import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledRadiusStage
import QG.Scalar.Integration.Operations.Schedule

/-! Subpower propagation through the greatest-root and two reciprocal prices. -/

noncomputable section

open Filter Set
open scoped Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Scalar.Integration

private theorem tubeRatio_subpower_const (c : ℝ) :
    subpower atTop r (fun _ => c) 0 := by
  intro ε hε
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  simpa only [Function.comp_apply, zero_add] using
    ((tendsto_rpow_atTop hε).comp hr).eventually_ge_atTop |c|

private theorem tubeRatio_subpower_mul {F G : ℕ → ℝ} (hF : subpower atTop r F 0)
    (hG : subpower atTop r G 0) : subpower atTop r (fun j => F j * G j) 0 := by
  intro ε hε
  filter_upwards [hF (ε / 2) (half_pos hε), hG (ε / 2) (half_pos hε)] with j h₁ h₂
  have hr : 0 < r j := by unfold r; positivity
  simp only [abs_mul, zero_add] at h₁ h₂ ⊢
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (Real.rpow_nonneg hr.le _)).trans_eq
    (by rw [← Real.rpow_add hr, add_halves])

private theorem tubeRatio_subpower_add {F G : ℕ → ℝ} (hF : subpower atTop r F 0)
    (hG : subpower atTop r G 0) : subpower atTop r (fun j => F j + G j) 0 := by
  intro ε hε
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hF (ε / 2) (half_pos hε), hG (ε / 2) (half_pos hε),
    ((tendsto_rpow_atTop (half_pos hε)).comp hr).eventually_ge_atTop (2 : ℝ)] with j h₁ h₂ hLarge
  have hr₀ : 0 < r j := by unfold r; positivity
  simp only [zero_add, Function.comp_apply] at h₁ h₂ hLarge ⊢
  calc
    _ ≤ |F j| + |G j| := abs_add_le _ _
    _ ≤ r j ^ (ε / 2) + r j ^ (ε / 2) := add_le_add h₁ h₂
    _ = 2 * r j ^ (ε / 2) := by ring
    _ ≤ r j ^ (ε / 2) * r j ^ (ε / 2) := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hr₀.le _)
    _ = r j ^ ε := by rw [← Real.rpow_add hr₀, add_halves]

private theorem tubeRatio_subpower_max {F G : ℕ → ℝ} (hF : subpower atTop r F 0)
    (hG : subpower atTop r G 0) : subpower atTop r (fun j => max (F j) (G j)) 0 := by
  intro ε hε
  filter_upwards [hF ε hε, hG ε hε] with j h₁ h₂
  exact abs_le.mpr ⟨(abs_le.mp h₁).1.trans (le_max_left _ _),
    max_le (abs_le.mp h₁).2 (abs_le.mp h₂).2⟩

private theorem tubeRatio_subpower_pow {F : ℕ → ℝ} (hF : subpower atTop r F 0) (m : ℕ) :
    subpower atTop r (fun j => F j ^ m) 0 := by
  induction m with
  | zero => simpa only [pow_zero] using tubeRatio_subpower_const 1
  | succ m ih => simpa only [pow_succ] using tubeRatio_subpower_mul ih hF

private theorem tubeRatio_subpower_sum {ι : Type*} (I : Finset ι) {F : ι → ℕ → ℝ}
    (hF : ∀ i ∈ I, subpower atTop r (F i) 0) :
    subpower atTop r (fun j => ∑ i ∈ I, F i j) 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tubeRatio_subpower_const 0
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact tubeRatio_subpower_add (hF i (Finset.mem_insert_self _ _))
      (ih fun q hq => hF q (Finset.mem_insert_of_mem hq))

private theorem tubeRatio_reciprocal_subpower {δ B : ℕ → ℝ}
    (hδ : subpower atTop r (fun j => (δ j)⁻¹) 0) (hB : subpower atTop r B 0) (m : ℕ) :
    subpower atTop r (fun j => regularHeatScheduledReciprocalPrice (δ j) (B j) m) 0 := by
  unfold regularHeatScheduledReciprocalPrice
  exact tubeRatio_subpower_mul
    (tubeRatio_subpower_mul (tubeRatio_subpower_const _)
      (tubeRatio_subpower_mul (tubeRatio_subpower_const _)
        (tubeRatio_subpower_pow (tubeRatio_subpower_max (tubeRatio_subpower_const _) hδ) _)))
    (tubeRatio_subpower_pow hB _)

private theorem tubeRatio_quotient_subpower {δ B : ℕ → ℝ} {D : ℕ → ℕ → ℝ}
    (hδ : subpower atTop r (fun j => (δ j)⁻¹) 0) (hB : subpower atTop r B 0)
    (m : ℕ) (hD : ∀ i ≤ m, subpower atTop r (fun j => D j i) 0) :
    subpower atTop r (fun j => regularHeatScheduledQuotientPrice (δ j) (B j) (D j) m) 0 := by
  unfold regularHeatScheduledQuotientPrice
  refine tubeRatio_subpower_sum (Finset.range (m + 1)) fun i hi => ?_
  exact tubeRatio_subpower_mul
    (tubeRatio_subpower_mul (tubeRatio_subpower_const _)
      (hD i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
    (tubeRatio_reciprocal_subpower hδ hB _)

private theorem tubeRatio_implicit_subpower {C : ℕ → ℝ} (hC : subpower atTop r C 0) (k : ℕ) :
    subpower atTop r (fun j => regularHeatScheduledImplicitBase (1 / 2) (C j) k) 0 := by
  induction k with
  | zero => exact tubeRatio_subpower_const 1
  | succ k ih =>
    unfold regularHeatScheduledImplicitBase
    apply tubeRatio_subpower_max ih
    exact tubeRatio_quotient_subpower (tubeRatio_subpower_const _)
      (tubeRatio_subpower_mul
        (tubeRatio_subpower_max (tubeRatio_subpower_const _)
          (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hC)) ih) k
      (fun i _ => tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hC)
        (tubeRatio_subpower_pow ih i))

/-- The displayed profile composes the implicit greatest-radius price,
the area/ADM quotient, and the aperture reciprocal. The two physical
floors may have different budget sequences. -/
def regularHeatScheduledTubeRatioPrice (δa δm Ba Bm Ceq Carea : ℝ) (n : ℕ) : ℝ :=
  regularHeatScheduledQuotientPrice δa Ba
    (regularHeatScheduledSixPrice δm Bm (regularHeatScheduledImplicitBase (1 / 2) Ceq 5) Carea) n

/-- At any fixed derivative order, the displayed ratio price is subpower
as soon as the primitive prices and both reciprocal floors are subpower. -/
theorem regularHeatScheduledTube_ratio_price_subpower (δa δm Ba Bm Ceq Carea : ℕ → ℝ)
    (ha : subpower atTop r (fun j => (δa j)⁻¹) 0) (hm : subpower atTop r (fun j => (δm j)⁻¹) 0)
    (hBa : subpower atTop r Ba 0) (hBm : subpower atTop r Bm 0)
    (hEq : subpower atTop r Ceq 0) (hArea : subpower atTop r Carea 0) (n : ℕ) :
    subpower atTop r
      (fun j => regularHeatScheduledTubeRatioPrice (δa j) (δm j) (Ba j) (Bm j) (Ceq j) (Carea j) n) 0 := by
  unfold regularHeatScheduledTubeRatioPrice
  apply tubeRatio_quotient_subpower ha hBa n
  intro i _
  unfold regularHeatScheduledSixPrice
  exact tubeRatio_subpower_add (tubeRatio_subpower_const _)
    (tubeRatio_quotient_subpower hm hBm i fun k _ =>
      tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hArea)
        (tubeRatio_subpower_pow
          (tubeRatio_subpower_max (tubeRatio_subpower_const _) (tubeRatio_implicit_subpower hEq 5)) k))

/-- A depth-uniform bound paid by the installed dyadic cost row is
subpower at the physical dyads. -/
theorem regularHeatScheduledTube_subpower_of_paid_depth (s : Schedule) (B : ℕ → ℝ)
    (hPaid : ∀ᶠ j in atTop, 0 ≤ B j ∧ B j ≤ r j ^ ScheduleInputs.exponent (s.m j)) :
    subpower atTop r B 0 := by
  intro ε hε
  have hDepth := (s.slow (fun j => (s.m j : ℝ)) (by simp)).1
  filter_upwards [hPaid, hDepth.eventually_ge_atTop (Real.sqrt (1 / ε))] with j hj hjDepth
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hDen : 0 < ((s.m j : ℝ) + 16) ^ 2 := by positivity
  have hExponent : ScheduleInputs.exponent (s.m j) ≤ ε := by
    unfold ScheduleInputs.exponent
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg (1 / ε))
      (hjDepth.trans (by linarith : (s.m j : ℝ) ≤ (s.m j : ℝ) + 16)) 2
    rw [Real.sq_sqrt (by positivity)] at hSq
    exact (div_le_iff₀ hDen).mpr (by linarith only [(div_le_iff₀ hε).mp hSq])
  simpa only [abs_of_nonneg hj.1, zero_add] using
    hj.2.trans (Real.rpow_le_rpow_of_exponent_le hr hExponent)

end QG.Scalar.Fields
