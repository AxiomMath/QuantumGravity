import QG.Scalar.Integration.SlowRows.RegisteredSlowPrice

/-! An inclusive real cap is the finite sum of its annular count slices. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem slow_count_band_cap {H : Hilbert} (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {t : ℝ} (ht : 0 ≤ t) :
    let N := (relativeEntry_countBandNumber V hV).spectral S
    (∑ m ∈ Finset.range (⌊t⌋₊ + 1), N.P {(m : ℝ)}) = N.P (Iic t) := by
  intro N
  let A := relativeEntry_countBandNumber V hV
  let I := Finset.range (⌊t⌋₊ + 1)
  apply ContinuousLinearMap.ext
  intro v
  rw [_root_.sum_apply]
  let y (m : ℕ) := N.P {(m : ℝ)} v
  change (∑ m ∈ I, y m) = N.P (Iic t) v
  apply S.ext
  intro n
  have hEach (m : ℕ) : ∀ᵐ q ∂volume, S.wave n (y m) q =
      if A.value n q ∈ ({(m : ℝ)} : Set ℝ) then S.wave n v q else 0 :=
    A.spectral_event S _ (measurableSet_singleton _) n v
  have hSum := Fields.wave_sum S I y n
  filter_upwards [hSum, ae_all_iff.mpr hEach, A.spectral_event S (Iic t) measurableSet_Iic n v]
    with q hsum heach hcap
  let d := ((Finset.univ : Finset (Fin n)).filter fun i => q i ∈ V).card
  have hValue : A.value n q = (d : ℝ) := by
    simp [A, d, relativeEntry_countBandNumber, Finset.sum_boole]
  have hPoint (m : ℕ) : S.wave n (y m) q = if m = d then S.wave n v q else 0 := by
    simpa only [hValue, mem_singleton_iff, Nat.cast_inj, eq_comm] using heach m
  have hMem : d ∈ I ↔ (d : ℝ) ≤ t := by
    change d ∈ Finset.range (⌊t⌋₊ + 1) ↔ _
    rw [Finset.mem_range_succ_iff]
    exact ⟨fun hd => (Nat.cast_le.mpr hd).trans (Nat.floor_le ht), Nat.le_floor⟩
  rw [hsum, hcap]
  simp only [Finset.sum_apply, hPoint, Finset.sum_ite_eq', hValue, mem_Iic, hMem]

/-- The annular cap includes precisely the integer counts at most its natural floor. -/
theorem slow_annular_cap (c : Constants) (lo hi : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let N := slowAnnularCount c lo hi k
    (∑ m ∈ Finset.range (⌊t⌋₊ + 1), N.P {(m : ℝ)}) = N.P (Iic t) :=
  slow_count_band_cap completedSectors _ ht

end QG.Scalar.Integration.RegisteredSplitting
