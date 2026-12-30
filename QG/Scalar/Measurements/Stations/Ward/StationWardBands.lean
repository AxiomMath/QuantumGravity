import QG.Scalar.Measurements.Stations.Ward.StationWardOverlap
import QG.Scalar.Measurements.Stations.Ward.StationWardBand
import QG.Scalar.Measurements.Stations.Waves.StationWaveSeparated

/-! Sum the comparable and excluded momentum regions on finite time lists. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Group the temporal frequencies using the width R of the comparison.
Each physical momentum occurs in at most three of the enlarged bands. -/
theorem stationWardBands {R L A : ℝ} (hR : 1 < R) (hL : 0 ≤ L) (hA : 0 ≤ A) :
    ∃ D > (0:ℝ), ∀ (S : Finset (ModeIndex × ℤ)) (z : ModeIndex × ℤ → RealFrameAmbient)
      (r : ModeIndex × ℤ → ℝ),
      (∀ H ≥ (1:ℝ), ∀ T ⊆ S, (∀ i ∈ T, 1+|(i.2:ℝ)| ∈ Ico H (R*H)) →
        ‖stationWardBand (H/R) (R^2*H) (∑ i ∈ T, z i)‖^2 ≤ L * ∑ i ∈ T, (r i)^2) →
      (∀ i ∈ S, let k := 1+|(i.2:ℝ)|
        ‖z i - stationWardBand (k/R) (R*k) (z i)‖ ≤
          A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) →
      ‖∑ i ∈ S, z i‖^2 ≤ D * ∑ i ∈ S, (r i)^2 := by
  classical
  obtain ⟨K,hK,separated⟩ := stationWaveSeparated
  refine ⟨2 * (3*L + K*A^2) + 1,by positivity,?_⟩
  intro S z r near far
  have hR₀ := zero_lt_one.trans hR
  let k (i : ModeIndex × ℤ) := 1+|(i.2:ℝ)|
  have blocks (i : ModeIndex × ℤ) : ∃ n : ℕ, k i ∈ Ico (R^n) (R*R^n) := by
    obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near
      (show 1 ≤ k i from le_add_of_nonneg_right (abs_nonneg _)) hR
    exact ⟨n,h₁,by rwa [← pow_succ']⟩
  choose n hn using blocks
  let I := S.image n
  let T (j : ℕ) := S.filter (fun i => n i = j)
  let P (j : ℕ) := stationWardBand (R^j/R) (R^2*R^j)
  let F (j : ℕ) := P j (∑ i ∈ T j, z i)
  let G (i : ModeIndex × ℤ) := z i - P (n i) (z i)
  have hMap : ∀ i ∈ S, n i ∈ I := fun i hi => Finset.mem_image_of_mem _ hi
  have split : (∑ i ∈ S, z i) = (∑ j ∈ I, F j) + ∑ i ∈ S, G i := by
    have eq : (∑ i ∈ S, P (n i) (z i)) = ∑ j ∈ I, F j := by
      rw [← Finset.sum_fiberwise_of_maps_to hMap (fun i => P (n i) (z i))]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [F]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    simp only [G,Finset.sum_sub_distrib,eq,add_sub_cancel]
  let Q := ∑ i ∈ S, (r i)^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF : ‖∑ j ∈ I, F j‖^2 ≤ 3 * (L * Q) := by
    apply (stationWardOverlap hR I F ?_).trans
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold Q
      rw [← Finset.sum_fiberwise_of_maps_to hMap (fun i => (r i)^2),Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      exact near (R^j) (one_le_pow₀ hR.le) (T j) (Finset.filter_subset _ _) fun i hi =>
        (Finset.mem_filter.mp hi).2 ▸ hn i
    · intro j _
      filter_upwards [stationWardBand_apply (R^j/R) (R^2*R^j) (∑ i ∈ T j, z i)]
        with p hp hne
      by_contra h
      have off : p ∉ {q : Space3 | 1+‖q‖ ∈ Ico (R^j/R) (R^2*R^j)} := h
      exact hne (hp.trans (indicator_of_notMem off _))
  have hG : ‖∑ i ∈ S, G i‖^2 ≤ K*A^2 * Q := by
    have bound (i) (hi : i ∈ S) :
        ‖G i‖ ≤ A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 := by
      have low := div_le_div_of_nonneg_right (hn i).1 hR₀.le
      have high : R*k i ≤ R^2*R^(n i) := by
        rw [pow_two,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hn i).2.le hR₀.le
      exact (stationWardBand_tail low high (f := z i) (g := z i)
        (Eventually.of_forall fun _ => le_rfl)).trans (far i hi)
    have h := separated (H := 1) le_rfl hA S G r bound
    rw [one_pow,div_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
    exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [split]
  have tri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (∑ j ∈ I, F j) (∑ i ∈ S, G i)) 2
  change _ ≤ _ * Q
  nlinarith only [tri,hF,hG,hQ,sq_nonneg (‖∑ j ∈ I, F j‖ - ‖∑ i ∈ S, G i‖)]

end QG.Scalar.Measurements.Stations
