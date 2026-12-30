import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitchIntegral

/-! Integrated switch bounds from weighted consecutive-pair energies. -/

open Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The pairs of consecutive path jets through order `j` control the switch
energy at that order, with a common constant for the whole finite list. -/
theorem stationWaveSwitch_energy {d : ℕ} {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i) :
    ∃ C > (0:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {ι : Type*} {I : Set ℝ}, IsOpen I → tsupport w ⊆ I →
      ∀ (U : ι → ℕ → ℝ → E) (a : ι → ℝ), (∀ m, 0 ≤ a m) →
      (∀ m, ∀ j ≤ d+1, ContinuousOn (U m j) I) →
      (∀ m, ∀ j < d+1, ∀ t ∈ I, HasDerivAt (U m j) (U m (j+1) t) t) →
      ∀ (e : ι → ℕ → ℝ → ℝ),
      (∀ m, ∀ i ≤ d, ∀ t ∈ I, ‖U m i t‖^2 + ‖U m (i+1) t‖^2 ≤ e m i t) →
      ∀ {X Q : ℝ}, 1 ≤ X → 0 ≤ Q →
      (∀ i ≤ d, ∀ t ∈ I, Summable (fun m => a m * e m i t) ∧
        (∑' m, a m * e m i t) ≤ B i * X^(2*i) * Q) →
      ∀ j ≤ d, let f := fun m => a m * ∫ t : ℝ, ‖iteratedDeriv j (stationWaveSwitch w (U m)) t‖^2
        Summable f ∧ (∑' m, f m) ≤ C * X^(2*j) * Q := by
  obtain ⟨A,hA,hIntegral⟩ := stationWaveSwitch_integral (d := d) hw hc
  let K := 1 + ∑ i ∈ Finset.range (d+1), B i
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hB i)
  refine ⟨A*K, mul_pos hA hK, ?_⟩
  intro E _ _ ι I ho hs U a ha hu hd e he X Q hX hQ hEnergy j hj
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hPrefix : (∑ i ∈ Finset.range (j+1), B i) ≤ K := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hj)) (fun i _ _ => hB i)).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  have hFinite (t : ℝ) (ht : t ∈ I) (S : Finset ι) :
      (∑ m ∈ S, a m * ∑ i ∈ Finset.range (j+2), ‖U m i t‖^2) ≤ K * X^(2*j) * Q := by
    have hPair (m : ι) :
        (∑ i ∈ Finset.range (j+2), ‖U m i t‖^2) ≤ ∑ i ∈ Finset.range (j+1), e m i t := by
      rw [Finset.sum_range_succ (f := fun i => ‖U m i t‖^2)]
      calc
        _ ≤ (∑ i ∈ Finset.range (j+1), ‖U m i t‖^2) +
              (∑ i ∈ Finset.range (j+1), ‖U m (i+1) t‖^2) :=
          add_le_add le_rfl (Finset.single_le_sum (f := fun i => ‖U m (i+1) t‖^2)
            (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self j)))
        _ = ∑ i ∈ Finset.range (j+1), (‖U m i t‖^2 + ‖U m (i+1) t‖^2) :=
          Finset.sum_add_distrib.symm
        _ ≤ _ := Finset.sum_le_sum fun i hi =>
          he m i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj) t ht
    have hWeighted (i : ℕ) (hi : i ≤ d) : ∑ m ∈ S, a m * e m i t ≤ B i * X^(2*i) * Q := by
      obtain ⟨hSum,hBound⟩ := hEnergy i hi t ht
      exact (hSum.sum_le_tsum S fun m _ => mul_nonneg (ha m)
        ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (he m i hi t ht))).trans hBound
    calc
      _ ≤ ∑ m ∈ S, a m * ∑ i ∈ Finset.range (j+1), e m i t :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hPair m) (ha m)
      _ = ∑ i ∈ Finset.range (j+1), ∑ m ∈ S, a m * e m i t := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.range (j+1), B i * X^(2*i) * Q :=
        Finset.sum_le_sum fun i hi => hWeighted i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)
      _ ≤ ∑ i ∈ Finset.range (j+1), B i * X^(2*j) * Q := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) (hB i)) hQ
      _ = (∑ i ∈ Finset.range (j+1), B i) * X^(2*j) * Q := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ K * X^(2*j) * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrefix (pow_nonneg hX₀ _)) hQ
  obtain ⟨hSum,hBound⟩ := hIntegral ho hs U a ha hu hd j hj (K * X^(2*j) * Q)
    (mul_nonneg (mul_nonneg hK.le (pow_nonneg hX₀ _)) hQ) hFinite
  exact ⟨hSum, hBound.trans_eq (by simp only [mul_assoc])⟩


end QG.Scalar.Measurements.Stations
