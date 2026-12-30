import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Recover angular powers from a full modal bound and a separate low-mode bound. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Above the degree threshold, the angular weight pays a power of the scale.
Below it, the omitted-list estimate controls the sum without using that gain. -/
theorem stationWaveAngularGain {ι : Type*} {D : ι → ℝ} {d N Q E G : ℝ} {j : ℕ}
    (hD : ∀ i, 0 ≤ D i) (hd : 0 < d) (hN : 1 ≤ N) (hQ : 0 ≤ Q) (hG : 0 ≤ G)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hFull : Summable f ∧ (∑' i, f i) ≤ E * N^(2*j+1) * Q)
    (low : ι → ℝ) (hl : ∀ i, 0 ≤ low i) (he : ∀ i, D i < d*N → f i ≤ low i)
    (hLow : Summable low ∧ (∑' i, low i) ≤ G * Q) :
    ∀ a : ℕ, a ≤ 2*j+1 →
      let g := fun i => f i / (1+D i)^a
      Summable g ∧ (∑' i, g i) ≤ (E / d^a + G) * N^(2*j+1-a) * Q := by
  intro a ha g
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hdN : 0 < d*N := mul_pos hd hNpos
  have hDen (i : ι) : 1 ≤ (1+D i)^a := one_le_pow₀ (le_add_of_nonneg_right (hD i))
  have hPoint (i : ι) : g i ≤ f i / (d*N)^a + low i := by
    change f i / (1+D i)^a ≤ _
    by_cases hi : D i < d*N
    · exact ((div_le_self (hf i) (hDen i)).trans (he i hi)).trans
        (le_add_of_nonneg_left (div_nonneg (hf i) (pow_nonneg hdN.le a)))
    · have hBase : d*N ≤ 1+D i := (le_of_not_gt hi).trans (le_add_of_nonneg_left zero_le_one)
      exact (div_le_div_of_nonneg_left (hf i) (pow_pos hdN a)
        (pow_le_pow_left₀ hdN.le hBase a)).trans (le_add_of_nonneg_right (hl i))
  have hScaled := hFull.1.div_const ((d*N)^a)
  have hMajorant := hScaled.add hLow.1
  have hg : Summable g :=
    Summable.of_nonneg_of_le (fun i => div_nonneg (hf i) (zero_le_one.trans (hDen i)))
      hPoint hMajorant
  refine ⟨hg, (hg.tsum_le_tsum hPoint hMajorant).trans ?_⟩
  rw [hScaled.tsum_add hLow.1, tsum_div_const]
  refine (add_le_add
    (div_le_div_of_nonneg_right hFull.2 (pow_nonneg hdN.le a)) hLow.2).trans ?_
  have hFullGain :
      E * N^(2*j+1) * Q / (d*N)^a = (E/d^a) * N^(2*j+1-a) * Q := by
    calc
      _ = E * (N^(2*j+1-a)*N^a) * Q / (d^a*N^a) := by
        rw [← pow_add, Nat.sub_add_cancel ha, mul_pow]
      _ = _ := by
        field_simp [ne_of_gt hd, ne_of_gt hNpos]
  rw [hFullGain, add_mul, add_mul]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hG (one_le_pow₀ hN)) hQ)

end QG.Scalar.Measurements.Stations
