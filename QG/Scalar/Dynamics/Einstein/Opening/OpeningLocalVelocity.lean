import QG.Scalar.Dynamics.Einstein.Opening.OpeningWeightRatio

/-! The translated shell velocity relative to the weighted label,
with one explicit factor of the local load. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

theorem opening_local_velocity {N : ℕ} {c : Constants}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (m : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (i : ℕ) {f : Amp} (hf : Amplitude f),
      Amplitude (weightAmp (labelWeight m) f) →
      let u := wickVertexDyadicStageLength (w.J i)
      normAmp (weightAmp (labelWeight m) (newtonCubicVelocity C w i hL hf)) ≤
        L * (K*u^(123+m)*openingLoad w i L f) * normAmp (weightAmp (labelWeight m) f) := by
  obtain ⟨K,hK,price⟩ := idealColourContact_physical_norm C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors
  let M := (4/c.hbar)*K
  have hM : 0 ≤ M := by unfold M; positivity [c.quantum]
  refine ⟨M*144^(m+1),by positivity,?_⟩
  intro L hL i f hf hw u
  let R := idealColourCutRadius w i
  let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
  let F := normAmp (weightAmp (labelWeight m) f)
  have hL₀ := zero_lt_one.trans_le hL
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  let hX := dilate_valid hL₀ (line_valid hf L)
  let b := idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX
  have hb : Amplitude b := idealColourVelocity_amplitude completedSectors c _ hX
  obtain ⟨hSupp,_,hLocal⟩ := idealColourVelocity_shell_local C (ramp c) (profile c)
    (profile_edges c).1 (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
    (newton_cubic_contacts C w i) hX
  have hPhysical : normAmp b ≤ M*u^122/R*d^2 := calc
    _ ≤ (4/c.hbar)*‖newtonCubicBlock C w i‖*d^2 := hLocal
    _ ≤ (4/c.hbar)*(K*u^122/R)*d^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (price i (newtonCubicContact C w i) (newton_cubic_contacts C w i))
        (by positivity [c.quantum])) (sq_nonneg _)
    _ = _ := by unfold M; ring
  obtain ⟨P,hP,hOut,hIn⟩ := opening_weight_ratio w i m hL₀
  let g := dilate L⁻¹ b
  have hg : Amplitude g := dilate_valid (inv_pos.mpr hL₀) hb
  let I := openingAnnulus w i L
  have he : weightAmp (labelWeight m) (I.indicator g) =ᵐ[volume] weightAmp (labelWeight m) g := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (inv_ne_zero hL₀.ne')).ae hSupp] with k hk
    by_cases h : k ∈ I
    · rw [weightAmp, weightAmp, indicator_of_mem h]
    · have hZero : g k = 0 := by
        have hB : b (L⁻¹ • k) = 0 := hk h
        funext j
        change _ * b (L⁻¹ • k) j = (0 : ℂ)
        rw [hB,Pi.zero_apply,mul_zero]
      rw [weightAmp, weightAmp, indicator_of_notMem h, hZero]
  have hNorm := (pulse_weight_indicator hg (openingAnnulus_measurable w i L)
    (LabelBounds.measurable_labelWeight m) hP hOut).2
  rw [normAmp_ae_eq he, show normAmp g = normAmp b from normAmp_dilate (inv_pos.mpr hL₀) b] at hNorm
  calc
    _ ≤ P * (M*u^122/R*d^2) := hNorm.trans (mul_le_mul_of_nonneg_left hPhysical hP)
    _ = M*u^122*(d/R) * (P*d) := by ring
    _ ≤ M*u^122*(d/R) * (L*(144*u)^(m+1)*F) :=
      mul_le_mul_of_nonneg_left (hIn hf hw) (by positivity)
    _ = L * (M*144^(m+1)*u^(123+m)*(d/R))*F := by
      rw [mul_pow,show 123+m = 122+(m+1) from by omega,pow_add]
      ring

end QG.Scalar.Dynamics.Einstein
