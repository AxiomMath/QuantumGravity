import QG.Scalar.Fields.Flight.Screen.FlightFrameAdjustment
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace
open private frame_point_add from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

theorem FlightFrameShift.sum {ι : Type*} (s : Finset ι) {b : ℝ}
    {M : ι → ℝ} {q : ι → Factor} (h : ∀ i ∈ s, FlightFrameShift b (M i) (q i)) :
    FlightFrameShift b (∑ i ∈ s, M i) (∑ i ∈ s, q i) := by
  have hWeighted (A : ι → FrameOp) (w : Space3 → ℝ) (R : ℝ)
      {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
      (he : amplitudePoint hg = (∑ i ∈ s, A i) (amplitudePoint hf))
      (hEach : ∀ i ∈ s, ∀ {a : Amp} (ha : Amplitude a),
        amplitudePoint ha = A i (amplitudePoint hf) →
        Amplitude (weightedAmp a w) ∧ normAmp (weightedAmp a w) ≤ M i * R) :
      Amplitude (weightedAmp g w) ∧ normAmp (weightedAmp g w) ≤ (∑ i ∈ s, M i) * R := by
    have hwzero : weightedAmp (0 : Amp) w = 0 := by
      funext k
      simp [weightedAmp]
    have hwadd (a b : Amp) : weightedAmp (a + b) w = weightedAmp a w + weightedAmp b w :=
      funext fun k => smul_add (w k) (a k) (b k)
    have hRep (t : Finset ι) (ht : t ⊆ s) :
        ∃ a : Amp, ∃ ha : Amplitude a,
          amplitudePoint ha = (∑ i ∈ t, A i) (amplitudePoint hf) ∧
          Amplitude (weightedAmp a w) ∧ normAmp (weightedAmp a w) ≤ (∑ i ∈ t, M i) * R := by
      classical
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨0, zero_amplitude, ?_, ?_, ?_⟩
        · apply Subtype.ext
          simp [amplitudePoint]
        · simpa only [hwzero] using zero_amplitude
        · simp only [hwzero, normAmp_zero, Finset.sum_empty, zero_mul, le_refl]
      | insert i t hi ih =>
        obtain ⟨a, ha, haeq, haw, hab⟩ := ih (fun j hj => ht (Finset.mem_insert_of_mem hj))
        obtain ⟨hr, hreq⟩ := flight_frame_rep (A i (amplitudePoint hf))
        obtain ⟨hrw, hrb⟩ := hEach i (ht (Finset.mem_insert_self i t)) hr hreq
        refine ⟨_, amplitude_add hr ha, ?_, ?_, ?_⟩
        · rw [frame_point_add hr ha, hreq, haeq, Finset.sum_insert hi, add_apply]
        · rw [hwadd]
          exact amplitude_add hrw haw
        · rw [hwadd, Finset.sum_insert hi, add_mul, ← ampLp_norm (amplitude_add hrw haw),
            ampLp_add hrw haw]
          exact (norm_add_le _ _).trans (add_le_add ((ampLp_norm hrw).trans_le hrb)
            ((ampLp_norm haw).trans_le hab))
    obtain ⟨a, ha, haeq, haw, hab⟩ := hRep s (fun _ hi => hi)
    have hLp : ampLp a = ampLp g := congrArg Subtype.val (haeq.trans he.symm)
    have hae : a =ᵐ[volume] g := (frameRep_ampLp ha).symm.trans (by
      rw [hLp]
      exact frameRep_ampLp hg)
    have hwae : weightedAmp a w =ᵐ[volume] weightedAmp g w :=
      hae.mono fun k hk => congrArg (w k • ·) hk
    have hgw : Amplitude (weightedAmp g w) := by
      refine ⟨fun i => (haw.1 i).ae_eq (hwae.fun_comp fun z => z i), ?_⟩
      filter_upwards [haw.2, hwae] with k hk he using he ▸ hk
    refine ⟨hgw, ?_⟩
    rw [← ampLp_norm hgw, ← ampLp_congr haw hgw hwae, ampLp_norm haw]
    exact hab
  let p : Factor := ∑ i ∈ s, q i
  have hLeft : p.1 = ∑ i ∈ s, (q i).1 := Prod.fst_sum
  have hRight : p.2 = ∑ i ∈ s, (q i).2 := Prod.snd_sum
  have hSide {A : FrameOp} (hA : A ∈ ({p.1, p.2} : Set FrameOp)) :
      ∃ B : ι → FrameOp, A = ∑ i ∈ s, B i ∧
        ∀ i ∈ s, B i ∈ ({(q i).1, (q i).2} : Set FrameOp) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl
    · exact ⟨fun i => (q i).1, hLeft, fun i _ => by simp⟩
    · exact ⟨fun i => (q i).2, hRight, fun i _ => by simp⟩
  change FlightFrameShift b (∑ i ∈ s, M i) p
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v
    simp only [hLeft, hRight, sum_apply, sum_inner, inner_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).1.1 u v
  · rw [hLeft]
    exact (norm_sum_le s (fun i => (q i).1)).trans (Finset.sum_le_sum fun i hi => (h i hi).1.2.1)
  · rw [hRight]
    exact (norm_sum_le s (fun i => (q i).2)).trans (Finset.sum_le_sum fun i hi => (h i hi).1.2.2.1)
  · intro j hj hj' A hA w f g hf hg he hfw
    obtain ⟨B, hB, hMem⟩ := hSide hA
    refine hWeighted B w (normAmp (weightedAmp f w)) hf hg (by rwa [hB] at he) ?_
    intro i hi a ha hae
    exact (h i hi).1.2.2.2 j hj hj' (B i) (hMem i hi) hf ha hae hfw
  · intro A hA f g hf hg he w
    obtain ⟨B, hB, hMem⟩ := hSide hA
    refine hWeighted B w (normAmp f) hf hg (by rwa [hB] at he) ?_
    intro i hi a ha hae
    exact (h i hi).2 (B i) (hMem i hi) hf ha hae

theorem FlightFrameShift.mono {b M N : ℝ} {q : Factor} (h : FlightFrameShift b M q)
    (hle : M ≤ N) : FlightFrameShift b N q := by
  obtain ⟨⟨had, hu, hv, hGraph⟩, hGain⟩ := h
  refine ⟨⟨had, hu.trans hle, hv.trans hle, ?_⟩, ?_⟩
  · intro j hj hj' A hA w f g hf hg he hfw
    obtain ⟨hm, hb⟩ := hGraph j hj hj' A hA hf hg he hfw
    exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))⟩
  · intro A hA f g hf hg he w
    obtain ⟨hm, hb⟩ := hGain A hA hf hg he
    exact ⟨hm, hb.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))⟩

end QG.Scalar.Fields
