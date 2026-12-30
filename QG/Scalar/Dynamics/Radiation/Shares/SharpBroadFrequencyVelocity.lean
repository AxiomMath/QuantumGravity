import QG.Scalar.Dynamics.Einstein.Opening.OpeningLocalVelocity

/-! The momentum-weighted velocity price on a translated shell. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

/-- On each opening annulus both physical weights have the same ratio bound. -/
private theorem broad_annular_weight {N : ℕ} {c : Constants} (w : SplittingWindows N c)
    {L : ℝ} (hL : 0 < L) (i : ℕ) {ω : Space3 → ℝ}
    (hw : ω = (fun k => ‖k‖) ∨ ω = (fun k => Real.sqrt (c.hbar * ‖k‖))) :
    let u := wickVertexDyadicStageLength (w.J i)
    ∃ P ≥ (0:ℝ), ∀ k ∈ openingAnnulus w i L, |ω k| ≤ P ∧ P ≤ (144*u)*|ω k| := by
  intro u
  let R := idealColourCutRadius w i
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hratio (k : Space3) (hk : k ∈ openingAnnulus w i L) :
      6*L/R ≤ (144*u)*‖k‖ := by
    calc
      _ = (144*u)*(L/(24*R*u)) := by field_simp; ring
      _ ≤ (144*u)*‖k‖ :=
        mul_le_mul_of_nonneg_left (openingAnnulus_bounds w i hL hk).1 (by positivity)
  rcases hw with rfl | rfl
  · refine ⟨6*L/R,by positivity,fun k hk => ?_⟩
    rw [abs_of_nonneg (norm_nonneg _)]
    exact ⟨(openingAnnulus_bounds w i hL hk).2,hratio k hk⟩
  · refine ⟨Real.sqrt (c.hbar * (6*L/R)),Real.sqrt_nonneg _,fun k hk => ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (openingAnnulus_bounds w i hL hk).2 c.quantum.le),?_⟩
    have hOne : 1 ≤ 144*u := by linarith only [hu]
    calc
      _ ≤ Real.sqrt ((144*u)*(c.hbar*‖k‖)) := Real.sqrt_le_sqrt
        ((mul_le_mul_of_nonneg_left (hratio k hk) c.quantum.le).trans_eq (mul_left_comm ..))
      _ = Real.sqrt (144*u) * Real.sqrt (c.hbar*‖k‖) := Real.sqrt_mul (by positivity) _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hOne))
        (Real.sqrt_nonneg _)

/-- On the translated shell the ratio between the largest and smallest
physical weights costs one power of the stage length. -/
theorem broad_physical_velocity {N : ℕ} {c : Constants}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) {ω : Space3 → ℝ}
    (hω : Measurable ω) (hKind : ω = (fun k => ‖k‖) ∨ ω = (fun k => Real.sqrt (c.hbar * ‖k‖))) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (i : ℕ) {f : Amp} (hf : Amplitude f),
      Amplitude (weightAmp ω f) →
      let u := wickVertexDyadicStageLength (w.J i)
      let v := weightAmp ω (newtonCubicVelocity C w i hL hf)
      Amplitude v ∧ normAmp v ≤
        L * (K*u^123*openingLoad w i L f) * normAmp (weightAmp ω f) := by
  obtain ⟨K, hK, hPrice⟩ := idealColourContact_physical_norm C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors
  let M := (4/c.hbar)*K
  have hM : 0 ≤ M := by unfold M; positivity [c.quantum]
  refine ⟨144*M, by positivity, ?_⟩
  intro L hL i f hf hw u v
  let R := idealColourCutRadius w i
  let I := openingAnnulus w i L
  let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
  let F := normAmp (weightAmp ω f)
  have hL₀ := zero_lt_one.trans_le hL
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  obtain ⟨P,hP,hBound⟩ := broad_annular_weight w hL₀ i hKind
  have hI : MeasurableSet I := openingAnnulus_measurable w i L
  have hOut (k : Space3) (hk : k ∈ I) : |ω k| ≤ P := (hBound k hk).1
  have hIn : P*d ≤ L*(144*u)*F := by
    let W := I.indicator (fun _ => P)
    have hDom (k : Space3) : |W k| ≤ (144*u)*|ω k| := by
      by_cases hk : k ∈ I
      · rw [show W k = P from indicator_of_mem hk _, abs_of_nonneg hP]
        exact (hBound k hk).2
      · rw [show W k = 0 from indicator_of_notMem hk _, abs_zero]
        positivity
    have hBound := (weightAmp_budget hf (measurable_const.indicator hI) hw
      (by positivity) hDom).2
    have hWeight : weightAmp W f = P • I.indicator f := by
      funext k a
      by_cases hk : k ∈ I <;> simp [W, weightAmp, hk, Complex.real_smul]
    rw [hWeight, normAmp_real_smul _ (amplitude_indicator hf hI), abs_of_nonneg hP] at hBound
    rw [show d = L * normAmp (I.indicator f) from (opening_local_center w i hL₀ hf).1,
      mul_left_comm, mul_assoc L]
    exact mul_le_mul_of_nonneg_left hBound hL₀.le
  let hX := dilate_valid hL₀ (line_valid hf L)
  let b := idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX
  have hb : Amplitude b := idealColourVelocity_amplitude completedSectors c _ hX
  obtain ⟨hSupp, _, hLocal⟩ := idealColourVelocity_shell_local C (ramp c) (profile c)
    (profile_edges c).1 (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
    (newton_cubic_contacts C w i) hX
  have hPhysical : normAmp b ≤ M*u^122/R*d^2 := calc
    _ ≤ (4/c.hbar)*‖newtonCubicBlock C w i‖*d^2 := hLocal
    _ ≤ (4/c.hbar)*(K*u^122/R)*d^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hPrice i (newtonCubicContact C w i) (newton_cubic_contacts C w i))
        (by positivity [c.quantum])) (sq_nonneg _)
    _ = _ := by unfold M; ring
  let g := dilate L⁻¹ b
  have hg : Amplitude g := dilate_valid (inv_pos.mpr hL₀) hb
  have he : weightAmp ω (I.indicator g) =ᵐ[volume] v := by
    change weightAmp ω (I.indicator g) =ᵐ[volume] weightAmp ω g
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (inv_ne_zero hL₀.ne')).ae hSupp] with k hk
    by_cases h : k ∈ I
    · rw [weightAmp, weightAmp, indicator_of_mem h]
    · have hZero : g k = 0 := by
        have hB : b (L⁻¹ • k) = 0 := hk h
        funext j
        change _ * b (L⁻¹ • k) j = (0 : ℂ)
        rw [hB, Pi.zero_apply, mul_zero]
      rw [weightAmp, weightAmp, indicator_of_notMem h, hZero]
  obtain ⟨hAmp, hNorm⟩ := pulse_weight_indicator hg hI hω hP hOut
  rw [normAmp_congr he, show normAmp g = normAmp b from normAmp_dilate (inv_pos.mpr hL₀) b] at hNorm
  refine ⟨(amplitude_congr he).mp hAmp, ?_⟩
  calc
    _ ≤ P * (M*u^122/R*d^2) := hNorm.trans (mul_le_mul_of_nonneg_left hPhysical hP)
    _ = M*u^122*(d/R) * (P*d) := by ring
    _ ≤ M*u^122*(d/R) * (L*(144*u)*F) := mul_le_mul_of_nonneg_left hIn (by positivity)
    _ = L * ((144*M)*u^123*openingLoad w i L f) * F := by
      change M*u^122*(d/R) * (L*(144*u)*F) = L * ((144*M)*u^123*(d/R)) * F
      ring
theorem broad_frequency_velocity {N : ℕ} {c : Constants}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (i : ℕ) {f : Amp} (hf : Amplitude f),
      Amplitude (weightAmp (fun k => ‖k‖) f) →
      let u := wickVertexDyadicStageLength (w.J i)
      let v := weightAmp (fun k => ‖k‖) (newtonCubicVelocity C w i hL hf)
      Amplitude v ∧ normAmp v ≤
        L * (K*u^123*openingLoad w i L f) * normAmp (weightAmp (fun k => ‖k‖) f) :=
  broad_physical_velocity C w measurable_norm (.inl rfl)

end QG.Scalar.Dynamics.Radiation
