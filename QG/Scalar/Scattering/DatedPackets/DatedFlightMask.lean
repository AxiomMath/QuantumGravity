import QG.Scalar.Scattering.Products.OrderedAxis
import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Boson.Primitive

/-! The literal low-energy mask on single-particle amplitudes and frame labels. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

private theorem datedFlight_mask_valid (R : ℝ) {g : Amp} (hg : Amplitude g) :
    Amplitude (fun k => if ‖k‖ ≤ R then g k else 0) := by
  let U : Set Space3 := {k | ‖k‖ ≤ R}
  have hU : MeasurableSet U := measurableSet_le continuous_norm.measurable measurable_const
  refine ⟨fun i => ?_, ?_⟩
  · have hIndicator :
        U.indicator (fun k => g k i) = (fun k => (if ‖k‖ ≤ R then g k else 0) i) := by
      funext k
      by_cases hk : ‖k‖ ≤ R <;> simp [U, hk]
    rw [← hIndicator]
    exact (hg.1 i).indicator (s := U) hU.nullMeasurableSet
  · filter_upwards [hg.2] with k hk
    by_cases h : ‖k‖ ≤ R
    · simpa only [ite_eq_left h] using hk
    · simpa only [ite_eq_right h] using screen_zero k

/-- Clipping the free energy at `c.hbar * R` on the single-particle range
is the radial momentum mask, retaining the boundary `‖k‖ = R`. -/
theorem datedFlight_single_mask {c : Constants} {x : Realized c} (p : Packets x)
    (R : ℝ) {g : Amp} (hg : Amplitude g) :
    let d : Amp := fun k => if ‖k‖ ≤ R then g k else 0
    Amplitude d ∧ inBand 0 R d ∧ x.F.energy.P (Set.Iic (c.hbar * R)) (p.single g) = p.single d := by
  intro d
  have hd : Amplitude d := datedFlight_mask_valid R hg
  refine ⟨hd, ?_, ?_⟩
  · exact ae_of_all _ fun k hk => ite_eq_right (fun h => hk ⟨norm_nonneg k, h⟩)
  · apply wave_extensionality x.F
    intro n
    have hEnergy := energy_wave x (E := Set.Iic (c.hbar * R)) measurableSet_Iic n (p.single g)
    by_cases hn : n = 1
    · subst n
      filter_upwards [hEnergy, single_wave p hg, single_wave p hd] with k hk hInput hOutput
      rw [hk, hInput, hOutput]
      have hCap : (freeTotal c.hbar k).1 ∈ Set.Iic (c.hbar * R) ↔ ‖k 0‖ ≤ R := by
        rw [Set.mem_Iic, freeTotal_time, Fin.sum_univ_one]
        exact mul_le_mul_iff_right₀ c.quantum
      by_cases h : ‖k 0‖ ≤ R
      · rw [ite_eq_left (hCap.mpr h)]
        funext i
        simp only [oneBody, d, ite_eq_left h]
      · rw [ite_eq_right (mt hCap.mp h)]
        funext i
        simp only [oneBody, d, ite_eq_right h, Pi.zero_apply]
    · filter_upwards [hEnergy, single_wave_others p hg n hn, single_wave_others p hd n hn]
        with k hk hInput hOutput
      simp only [hk, hInput, hOutput, Pi.zero_apply, ite_self]

/-- The same free-energy clip on the first configuration power comes from
masking the underlying real frame label. -/
theorem datedFlight_power_mask {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (R : ℝ) (h : realFrameSpace) :
    ∃ u : realFrameSpace,
      (frameRep u =ᵐ[volume] fun k => if ‖k‖ ≤ R then frameRep h k else 0) ∧
      x.F.energy.P (Set.Iic (c.hbar * R)) (orderedPower S 1 h) = orderedPower S 1 u := by
  let d : Amp := fun k => if ‖k‖ ≤ R then frameRep h k else 0
  have hReal : RealSection d := by
    refine ⟨datedFlight_mask_valid R (frameRep_real h).1, ?_⟩
    filter_upwards [(frameRep_real h).2] with k hk
    funext a
    change conj (d (-k) a) = d k a
    by_cases hR : ‖k‖ ≤ R
    · simpa only [d, norm_neg, ite_eq_left hR, realMate] using congrFun hk a
    · simp only [d, norm_neg, ite_eq_right hR, Pi.zero_apply, map_zero]
  let u := realFrameOfAmp d hReal
  have hu : frameRep u =ᵐ[volume] d := realFrameOfAmp_rep d hReal
  refine ⟨u, hu, ?_⟩
  let e : Amp := fun k => if ‖k‖ ≤ R then configuration h k else 0
  have hConfig : configuration u =ᵐ[volume] e := by
    apply (undo_congr hu).trans
    refine ae_of_all _ fun k => ?_
    funext a
    by_cases hR : ‖k‖ ≤ R <;> simp [configuration, undoScalar, d, e, hR]
  obtain ⟨he, _, hCut⟩ := datedFlight_single_mask p R (config_valid h)
  rw [orderedPower_single p S hF h, orderedPower_single p S hF u, hCut]
  exact ((single_eq_iff p (config_valid u) he).mpr hConfig).symm

/-- The difference from any frame representative of the low mask is represented
by the complementary mask, which vanishes on the retained boundary. -/
theorem datedFlight_frame_compl (R : ℝ) (h u : realFrameSpace)
    (hu : frameRep u =ᵐ[volume] fun k => if ‖k‖ ≤ R then frameRep h k else 0) :
    frameRep (h - u : realFrameSpace) =ᵐ[volume]
      fun k => if ‖k‖ ≤ R then 0 else frameRep h k := by
  filter_upwards [frameRep_sub h u, hu] with k hSub hLow
  rw [hSub, Pi.sub_apply, hLow]
  by_cases hR : ‖k‖ ≤ R <;> simp [hR]

end QG.Scalar.Scattering
