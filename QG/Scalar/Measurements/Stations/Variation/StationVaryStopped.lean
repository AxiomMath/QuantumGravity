import QG.Scalar.Measurements.Stations.Variation.StationVaryCommon
import QG.Scalar.Measurements.Stations.Variation.StationVarySubset

/-! The joined displacement when station axes stop at separate dates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

open Geometry.DifferenceProof (mapRealSum normCongr)

set_option autoImplicit false

theorem stationVary_stopped {ι : Type} [Fintype ι] {N : ℕ} {b C R T : ℝ}
    {f : ι → Bool → Amp} (h : stationBoundedAxesOn N b C f) (hC : 0 ≤ C)
    (U : ℝ → Amp → Amp) (hU : ∀ s, BoundedReal (U s)) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (h₀ : ∀ a, Amplitude a → U 0 a =ᵐ[volume] a)
    (hd : ∀ a, Amplitude a → Amplitude (weightedAmp a (fun p => 1+b*‖p‖)) →
      ∀ s ∈ Icc 0 T, ∃ v : RealFrameAmbient,
        HasDerivAt (fun x => ampLp (U x a)) v s ∧
        ‖v‖ ≤ R * normAmp (weightedAmp a (fun p => 1+b*‖p‖)))
    (t : ι → Bool → ℝ) (ht : ∀ i j, t i j ∈ Icc 0 T) (z : ι → Bool → ℝ) :
    normAmp ((∑ i, ∑ j, z i j • U (t i j) (f i j)) - ∑ i, ∑ j, z i j • f i j) ≤
      R*(C*N*Real.sqrt (∑ i, ∑ s, (z i s)^2))*T := by
  let K := C * N * Real.sqrt (∑ i, ∑ j, (z i j)^2)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC (Nat.cast_nonneg N)) (Real.sqrt_nonneg _)
  have hf (i : ι × Bool) : Amplitude (f i.1 i.2) := by
    rcases i with ⟨i, _ | _⟩
    · exact (h.1.1 i).1
    · exact (h.1.1 i).2
  have hBound (S : Finset (ι × Bool)) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ∃ v : RealFrameAmbient,
        HasDerivAt (fun x => ampLp (U x (∑ i ∈ S, z i.1 i.2 • f i.1 i.2))) v s ∧
        ‖v‖ ≤ R * K := by
    obtain ⟨ha, hg, hgBound⟩ := stationVary_subset h hC z S
    obtain ⟨v, hv, hvBound⟩ := hd _ ha hg s hs
    exact ⟨v, hv, hvBound.trans (mul_le_mul_of_nonneg_left hgBound hR)⟩
  have hCommon := stationVary_common U hU (mul_nonneg hR hK) hT
    (fun i : ι × Bool => t i.1 i.2) (fun i => ht i.1 i.2)
    (fun i => f i.1 i.2) hf (fun i => z i.1 i.2) hBound
  have hInitial :
      (∑ i : ι × Bool, z i.1 i.2 • U 0 (f i.1 i.2)) =ᵐ[volume]
        ∑ i : ι × Bool, z i.1 i.2 • f i.1 i.2 := by
    have hMap := mapRealSum (hU 0) (Finset.univ : Finset (ι × Bool)) (fun i => z i.1 i.2)
      (u := fun i => f i.1 i.2) (fun i _ => hf i)
    have hInput : Amplitude (∑ i : ι × Bool, z i.1 i.2 • f i.1 i.2) :=
      (stationVary_subset h hC z Finset.univ).1
    exact hMap.symm.trans (h₀ _ hInput)
  simp only [Fintype.sum_prod_type] at hCommon hInitial
  exact (normCongr (EventuallyEq.rfl.sub hInitial.symm)).trans_le hCommon

end QG.Scalar.Measurements.Stations
