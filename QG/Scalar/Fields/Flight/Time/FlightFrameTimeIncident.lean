import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra
import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots

/-! Radius-ten incident packets give uniform slot moments in both phases. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry Filter MeasureTheory Set Metric

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

local notation "Slots" => Component → FourierLp
theorem flight_frame_time_incident {U : amplitudeSpace →L[ℂ] (Slots)}
    (hU : ∀ (u : amplitudeSpace) (i : Component), ⇑(U u i) =ᵐ[volume] fun k => frameRep u.val k i)
    {s : ℝ} (hs : 2 ≤ s) {d : Space3} (hd : ‖d‖ = 1)
    {z : Amp} (hz : Amplitude z) (hn : normAmp z = 1) (hsup : tsupport z ⊆ ball (s^2 • d) 10) :
    let y := amplitudePoint hz
    ∀ v ∈ ({y,Complex.I • y} : Set amplitudeSpace), ‖v‖ = 1 ∧
      (∀ m : ℕ, ∀ i, FlightFrameMoment s d m (U v i) (6^m * ‖U‖)) ∧
      ∀ᵐ k ∂volume, frameRep v.val k ≠ 0 → s^2 ≤ ‖k‖ + 10 := by
  intro y v hv
  obtain ⟨ζ, hζ, rfl⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ v = ζ • y := by
    rcases mem_insert_iff.mp hv with hv | hv
    · exact ⟨1, norm_one, by rw [hv, one_smul]⟩
    · exact ⟨Complex.I, Complex.norm_I, mem_singleton_iff.mp hv⟩
  have hyNorm : ‖y‖ = 1 := (ampLp_norm hz).trans hn
  have hNorm : ‖ζ • y‖ = 1 := by rw [norm_smul, hζ, hyNorm, one_mul]
  have hRep : frameRep (ζ • y : amplitudeSpace).val =ᵐ[volume] ζ • z :=
    (frameRep_smul ζ y.val).trans ((frameRep_ampLp hz).const_smul ζ)
  have hSupport : ∀ᵐ k ∂volume, frameRep (ζ • y : amplitudeSpace).val k ≠ 0 →
      k ∈ ball (s^2 • d) 10 := by
    filter_upwards [hRep] with k hk hNonzero
    apply hsup (subset_tsupport z ?_)
    intro hZero
    exact hNonzero (by simp only [hk, Pi.smul_apply, hZero, smul_zero])
  have hDistance (k : Space3) (hk : k ∈ ball (s^2 • d) 10) : ‖k - s^2 • d‖ < 10 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hk
  refine ⟨hNorm, ?_, ?_⟩
  · have hs₀ : 0 < s := (by norm_num : (0:ℝ) < 2).trans_le hs
    have hInv : s⁻¹ ≤ (1/2 : ℝ) := by
      simpa only [one_div] using (inv_le_inv₀ hs₀ (by norm_num : (0:ℝ) < 2)).2 hs
    have hOffset (k : Space3) (hk : k ∈ ball (s^2 • d) 10) : flightFrameOffset s d k ≤ 6 := by
      rw [flightFrameOffset, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₀.le)]
      have h := mul_le_mul hInv (hDistance k hk).le (norm_nonneg _) (by norm_num)
      linarith only [h]
    have hOffsetCont : Continuous (flightFrameOffset s d) :=
      continuous_const.add ((continuous_id.sub continuous_const).const_smul s⁻¹).norm
    intro m i
    let f := U (ζ • y) i
    have hf : ∀ᵐ k ∂volume, f k ≠ 0 → k ∈ ball (s^2 • d) 10 := by
      filter_upwards [hU (ζ • y) i, hSupport] with k hk hsupp hNonzero
      exact hsupp (fun hZero => hNonzero (by simp only [f, hk, hZero, Pi.zero_apply]))
    have hfNorm : ‖f‖ ≤ ‖U‖ := by
      have h := (norm_le_pi_norm (U (ζ • y)) i).trans (U.le_opNorm (ζ • y))
      simpa only [f, hNorm, mul_one] using h
    let w (k : Space3) := (flightFrameOffset s d k)^m • f k
    let g : Space3 → ℂ := (6:ℝ)^m • (⇑f)
    have hw : AEStronglyMeasurable w volume :=
      (hOffsetCont.pow m).aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
    have hg : MemLp g 2 volume := (Lp.memLp f).const_smul _
    have hScale : 0 ≤ (6:ℝ)^m := by positivity
    have hDom : ∀ᵐ k ∂volume, ‖w k‖ ≤ ‖g k‖ := by
      filter_upwards [hf] with k hk
      change ‖(flightFrameOffset s d k)^m • f k‖ ≤ ‖(6:ℝ)^m • f k‖
      by_cases hfk : f k = 0
      · rw [hfk, smul_zero, smul_zero]
      · have hOff₀ : 0 ≤ flightFrameOffset s d k := by unfold flightFrameOffset; positivity
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hOff₀ _),
          Real.norm_of_nonneg hScale]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hOff₀ (hOffset k (hk hfk)) m)
          (norm_nonneg _)
    refine ⟨hg.of_le hw hDom, ?_⟩
    change lpNorm w 2 volume ≤ (6:ℝ)^m * ‖U‖
    calc
      _ ≤ lpNorm g 2 volume := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hw hDom)
      _ = (6:ℝ)^m * ‖f‖ := by
        dsimp only [g]
        rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hScale,
          ← toReal_eLpNorm, ← Lp.norm_def]
      _ ≤ (6:ℝ)^m * ‖U‖ := mul_le_mul_of_nonneg_left hfNorm hScale
  · filter_upwards [hSupport] with k hk hNonzero
    calc
      s^2 = ‖s^2 • d‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg s), hd, mul_one]
      _ = ‖(s^2 • d-k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖s^2 • d-k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ ‖k‖ + 10 := by
        rw [norm_sub_rev]
        linarith only [hDistance k (hk hNonzero)]

end QG.Scalar.Fields
