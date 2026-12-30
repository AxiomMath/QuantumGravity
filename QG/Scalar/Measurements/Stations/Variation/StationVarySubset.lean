import QG.Scalar.Measurements.Stations.Pulses.StationArrayMixProfiles

/-! First graph control on any subset of the station axes. -/

noncomputable section

open QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Masking an arbitrary subset of port and mate coordinates preserves
the graph estimate in the full coefficient norm. -/
theorem stationVary_subset {ι : Type} [Fintype ι] {N : ℕ} {b C : ℝ}
    {f : ι → Bool → Amp} (h : stationBoundedAxesOn N b C f) (hC : 0 ≤ C)
    (z : ι → Bool → ℝ) (S : Finset (ι × Bool)) :
    let u := ∑ i ∈ S, z i.1 i.2 • f i.1 i.2
    let g := weightedAmp u (fun p => 1+b*‖p‖)
    Amplitude u ∧ Amplitude g ∧ normAmp g ≤ C*N*Real.sqrt (∑ i, ∑ s, (z i s)^2) := by
  classical
  intro u g
  let a (i : ι) (s : Bool) := if (i,s) ∈ S then z i s else 0
  have hSum : (∑ i, ∑ s, a i s • f i s) = u := by
    calc
      _ = ∑ i : ι × Bool, a i.1 i.2 • f i.1 i.2 := (Fintype.sum_prod_type _).symm
      _ = ∑ i ∈ S, a i.1 i.2 • f i.1 i.2 :=
        (Finset.sum_subset (Finset.subset_univ S)
          (fun i _ hi => by simp [a, hi])).symm
      _ = u := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [a, hi]
  have hMask : (∑ i, ∑ s, (a i s)^2) ≤ ∑ i, ∑ s, (z i s)^2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => ?_
    by_cases hs : (i,s) ∈ S
    · simp [a, hs]
    · simpa [a, hs] using sq_nonneg (z i s)
  have hBounds := h.2 a
  dsimp only at hBounds
  rw [hSum] at hBounds
  have hOne : weightedAmp u (fun _ => 1) = u := by
    funext p
    exact one_smul ℝ (u p)
  have hU : Amplitude u := by
    simpa only [pow_zero, hOne] using (hBounds.2.2.2 0 (by decide)).1
  have hGraph := hBounds.2.2.2 1 (by decide)
  have hg : Amplitude g ∧ normAmp g ≤ C*N*Real.sqrt (∑ i, ∑ s, (a i s)^2) := by
    simpa only [g, pow_one] using hGraph
  exact ⟨hU, hg.1, hg.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMask)
    (mul_nonneg hC (Nat.cast_nonneg _)))⟩

end QG.Scalar.Measurements.Stations
