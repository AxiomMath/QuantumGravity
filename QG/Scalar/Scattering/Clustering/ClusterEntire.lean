import QG.Scalar.Scattering.Clustering.ClusterJoin
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Binary Fock multiplication for vectors summable at every exponential count weight. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

open private config_total from QG.Boson.Removal.Extension
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin

variable {H : Hilbert} (S : Sectors H)

/-- Absolute summability of the occupation components at every exponential weight. -/
def CountEntire (v : H.E) : Prop :=
  ∀ B : ℝ, 1 ≤ B → Summable (fun n : ℕ => B^n * ‖orderedCount S n v‖)

/-- The weighted sum of the norms of the occupation components. -/
def countMass (B : ℝ) (v : H.E) : ℝ :=
  ∑' n : ℕ, B^n * ‖orderedCount S n v‖

private theorem clusterEntire_split_project (i j : ℕ) (u v : H.E) :
    (orderedSplit S i j).adjoint (orderedPure u v) =
      (orderedSplit S i j).adjoint (orderedPure (orderedCount S i u) (orderedCount S j v)) := by
  apply eqByTotal (config_total S)
  intro h
  have hPair (k : ℕ) (x : H.E) :
      ⟪orderedPower S k h, orderedCount S k x⟫_ℂ = ⟪orderedPower S k h, x⟫_ℂ := by
    calc
      _ = ⟪orderedPower S k h, (orderedCount S k).adjoint x⟫_ℂ := by
        rw [orderedCount_adjoint]
      _ = _ := by rw [ContinuousLinearMap.adjoint_inner_right, orderedCount_power]
  simp only [ContinuousLinearMap.adjoint_inner_right, orderedSplit_exp, orderedPure_inner, hPair]

private theorem clusterEntire_split_bound (i j : ℕ) (u v : H.E) :
    ‖(orderedSplit S i j).adjoint (orderedPure u v)‖ ≤
      (2 : ℝ)^(i+j) * (‖orderedCount S i u‖ * ‖orderedCount S j v‖) := by
  rw [clusterEntire_split_project S i j u v]
  have hChoose : ((i+j).choose i : ℝ) ≤ (2 : ℝ)^(i+j) := by
    exact_mod_cast Nat.choose_le_two_pow (i+j) i
  have hRoot : Real.sqrt ((i+j).choose i) ≤ (2 : ℝ)^(i+j) :=
    (Real.sqrt_le_sqrt hChoose).trans (Real.sqrt_le_self_iff.mpr (Or.inr
      (one_le_pow₀ (by norm_num))))
  refine ((orderedSplit S i j).adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map, orderedPure_norm]
  exact mul_le_mul_of_nonneg_right ((orderedSplit_norm_le S i j).trans hRoot) (by positivity)

private def clusterProductCount (u v : H.E) (n : ℕ) : H.E :=
  ∑ i ∈ Finset.range (n+1), (orderedSplit S i (n-i)).adjoint (orderedPure u v)

private theorem clusterProductCount_fixed (u v : H.E) (n : ℕ) :
    orderedCount S n (clusterProductCount S u v n) = clusterProductCount S u v n := by
  rw [clusterProductCount, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := orderedSplit_adjoint_count S i (n-i) (orderedPure u v)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at h
  exact h

private theorem clusterProductCount_weight (B : ℝ) (hB : 1 ≤ B) {u v : H.E}
    (hu : CountEntire S u) (hv : CountEntire S v) :
    Summable (fun n : ℕ => B^n * ‖clusterProductCount S u v n‖) ∧
      (∑' n : ℕ, B^n * ‖clusterProductCount S u v n‖) ≤
        countMass S (2*B) u * countMass S (2*B) v := by
  let a (i : ℕ) := (2*B)^i * ‖orderedCount S i u‖
  let b (j : ℕ) := (2*B)^j * ‖orderedCount S j v‖
  have ha : Summable a := hu (2*B) (by linarith)
  have hb : Summable b := hv (2*B) (by linarith)
  have hB₀ : 0 ≤ B := by linarith
  have hab := ha.mul_of_nonneg hb (fun i => by dsimp [a]; positivity)
    (fun j => by dsimp [b]; positivity)
  have hConv := summable_sum_mul_range_of_summable_mul hab
  have hBound (n : ℕ) :
      B^n * ‖clusterProductCount S u v n‖ ≤
        ∑ i ∈ Finset.range (n+1), a i * b (n-i) := by
    unfold clusterProductCount
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hB₀ _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hAdd := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    calc
      _ ≤ B^n * ((2 : ℝ)^(i+(n-i)) * (‖orderedCount S i u‖ * ‖orderedCount S (n-i) v‖)) :=
        mul_le_mul_of_nonneg_left (clusterEntire_split_bound S i (n-i) u v) (pow_nonneg hB₀ _)
      _ = a i * b (n-i) := by
        dsimp [a, b]
        have hPow := pow_add B i (n-i)
        rw [hAdd] at hPow
        simp only [hPow, pow_add (2 : ℝ) i (n-i), mul_pow]
        ring
  have hSum := Summable.of_nonneg_of_le
    (fun n : ℕ => mul_nonneg (pow_nonneg hB₀ n) (norm_nonneg (clusterProductCount S u v n)))
    hBound hConv
  exact ⟨hSum,
    (hSum.tsum_le_tsum hBound hConv).trans_eq (ha.tsum_mul_tsum_eq_tsum_sum_range hb hab).symm⟩

/-- The product of two count-entire vectors exists and obeys the weighted
Cauchy product bound with twice the input count weight. -/
theorem exists_multiplies_countEntire (ħ : ℝ) {u v : H.E}
    (hu : CountEntire S u) (hv : CountEntire S v) :
    ∃ z : H.E, Multiplies (S.fock ħ) u v z ∧ CountEntire S z ∧
      ∀ B : ℝ, 1 ≤ B → countMass S B z ≤ countMass S (2*B) u * countMass S (2*B) v := by
  have hNorm : Summable (fun n => ‖clusterProductCount S u v n‖) := by
    simpa only [one_pow, one_mul] using (clusterProductCount_weight S 1 le_rfl hu hv).1
  let z := ∑' n : ℕ, clusterProductCount S u v n
  have hz (n : ℕ) : orderedCount S n z = clusterProductCount S u v n := by
    change orderedCount S n (∑' m : ℕ, clusterProductCount S u v m) = _
    rw [(orderedCount S n).map_tsum hNorm.of_norm, tsum_eq_single n]
    · exact clusterProductCount_fixed S u v n
    · intro m hm
      nth_rw 1 [← clusterProductCount_fixed S u v m]
      rw [orderedCount_count, ite_eq_right hm.symm]
  refine ⟨z, (multiplies_iff_orderedCount S ħ u v z).mpr hz, ?_, ?_⟩
  · intro B hB
    simp only [hz]
    exact (clusterProductCount_weight S B hB hu hv).1
  · intro B hB
    simp only [countMass, hz]
    exact (clusterProductCount_weight S B hB hu hv).2

end QG.Scalar.Scattering
