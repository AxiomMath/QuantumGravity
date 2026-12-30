import QG.Boson.AmpSpace

/-! A uniform energy range around a compact amplitude image. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

/-- A compact amplitude image with positive norms has a fixed neighborhood
whose squared amplitudes lie in a bounded interval away from zero. -/
theorem newton_energy_range {P : Set Amp}
    (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p) (hK : IsCompact (ampLp '' P)) :
    ∃ b > (0 : ℝ), ∃ B > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ p ∈ P, ∀ {q : Amp}, Amplitude q → normAmp (q - p) ≤ r → normAmp q ^ 2 ∈ Icc b B := by
  by_cases hNonempty : (ampLp '' P).Nonempty
  · obtain ⟨u, hu, hMin⟩ := hK.exists_isMinOn hNonempty continuous_norm.continuousOn
    obtain ⟨v, _, hMax⟩ := hK.exists_isMaxOn hNonempty continuous_norm.continuousOn
    have huPos : 0 < ‖u‖ := by
      obtain ⟨p, hp, rfl⟩ := hu
      rw [ampLp_norm (hP p hp).1]
      exact (hP p hp).2
    have hvPos : 0 < ‖v‖ := huPos.trans_le (hMax hu)
    refine ⟨(‖u‖ / 2) ^ 2, by positivity, (‖v‖ + ‖u‖ / 2) ^ 2, by positivity,
      ‖u‖ / 2, by positivity, ?_⟩
    intro p hp q hq hNear
    have hpAmp := (hP p hp).1
    have hpImage := mem_image_of_mem ampLp hp
    have hpLower : ‖u‖ ≤ normAmp p := by
      rw [← ampLp_norm hpAmp]
      exact hMin hpImage
    have hpUpper : normAmp p ≤ ‖v‖ := by
      rw [← ampLp_norm hpAmp]
      exact hMax hpImage
    have hDiff := abs_norm_sub_norm_le (ampLp q) (ampLp p)
    rw [ampLp_norm hq, ampLp_norm hpAmp, ← ampLp_sub hq hpAmp,
      ampLp_norm (amplitude_sub hq hpAmp)] at hDiff
    obtain ⟨hLower, hUpper⟩ := abs_le.mp (hDiff.trans hNear)
    have hqNonneg : 0 ≤ normAmp q := by rw [← ampLp_norm hq]; exact norm_nonneg _
    exact ⟨pow_le_pow_left₀ (by positivity) (by linarith) 2,
      pow_le_pow_left₀ hqNonneg (by linarith) 2⟩
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos,
      fun p hp _ _ _ => (hNonempty ⟨ampLp p, mem_image_of_mem ampLp hp⟩).elim⟩

end QG.Scalar.Fields
