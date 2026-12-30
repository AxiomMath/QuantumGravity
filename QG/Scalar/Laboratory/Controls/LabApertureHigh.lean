import QG.Scalar.Laboratory.Controls.PacketEnvelopes
import QG.Scalar.Laboratory.Dials.ClockFourierBank
import QG.Scalar.Laboratory.Controls.LabApertureProjection

/-! The forty high aperture columns at the physical carrier centres. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab QG.Canonical.InstalledSupply ClockFourier

open private pair_zero_of_disjoint from QG.Scalar.Laboratory.Dials.ClockFourierBank

/-- The high slots have positive width only on the positive-index
tail. The aperture in the laboratory delivery is eventually quantified. -/
theorem labAperture_zero_isEmpty {c : Constants} {x : Realized c} {w : Field x} {d : ℕ} :
    IsEmpty (Aperture w 0 d) where
  false Z := by
    obtain ⟨i, hi⟩ := Z.all (some (0 : Fin 40))
    have hz : Z.f i = 0 := by
      funext k
      by_contra hk
      have h := (Z.finite.2 i).2 k (show k ∈ Function.support (Z.f i) from hk)
      rw [hi] at h
      have hf := h.2.1
      norm_num at hf
      exact (not_lt_of_ge (abs_nonneg _)) hf
    have h := Z.basis i i
    rw [hz, ite_eq_left rfl] at h
    simp [pairAmp] at h

/-- All forty high columns are orthonormal at their actual resolved
slots. One radius controls the axial Fourier offsets at each scale. -/
theorem eventually_labAperture_highModes {c : Constants} (x : Realized c) :
    ∃ C ≥ (1 : ℝ), ∀ (ξ : ℕ → ℝ) (hξ : ∀ j, 0 < ξ j),
      (∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ ξ j) →
      ∀ᶠ j : ℕ in atTop,
        let E := packetEnvelopes (ξ j) (hξ j)
        let R := max 1 (C / ξ j)
        (∀ i, resolvedSlot c j R (packetAmp c E j i) (some i)) ∧
        ∀ i l, pairAmp (packetAmp c E j i) (packetAmp c E j l) = if i = l then 1 else 0 := by
  obtain ⟨U, _, hConfined⟩ := packetEnvelopes_confined
  obtain ⟨_, _, hSupply⟩ := normalizedPacketSupply x
  let C := max 1 U
  refine ⟨C, le_max_left _ _, fun ξ hξ hWidth => ?_⟩
  filter_upwards [(hSupply ξ hξ hWidth).2] with j hj
  intro E R
  constructor
  · intro i
    refine ⟨(hj.1 i).1, fun k hk => ?_⟩
    have htk := subset_closure hk
    have hK := (hConfined (ξ j) (hξ j) i).1 (packetAmp_support E j i htk)
    rw [Metric.mem_ball, dist_zero_right] at hK
    change ‖(ξ j) • packetShift j i ((physicalS j*c.length) • k)‖ < U at hK
    rw [norm_smul,
      Real.norm_of_nonneg (hξ j).le] at hK
    have hDisplacement : ‖packetShift j i ((physicalS j*c.length) • k)‖ ≤ R :=
      ((le_div_iff₀ (hξ j)).mpr
        ((mul_comm _ _).le.trans (hK.le.trans (le_max_right 1 U)))).trans (le_max_right _ _)
    have hc : physicalS j * side i * bandSlot j i = tone (some i) * physicalS j * carrier j := by
      simp only [tone, bandSlot]
      ring
    refine ⟨?_, (hj.1 i).2.2 k htk |>.2.1, fun a b => ?_⟩
    · simpa only [packetShift, hc] using hDisplacement
    · simp [packetAmp, sc, tt]
  · intro i l
    by_cases h : i = l
    · subst l
      simpa using (hj.1 i).2.1
    · rw [ite_eq_right h]
      exact pair_zero_of_disjoint (hj.2 i l h)

end QG.Scalar.Laboratory
