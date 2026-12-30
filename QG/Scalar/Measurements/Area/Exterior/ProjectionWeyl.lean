import QG.Scalar.Measurements.Area.Exterior.ProjectionRates

/-! The two original Weyl multipliers on the full infrared residual. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private correctedPacket_memLp from QG.Scalar.Measurements.Area.Exterior.Screen
open private mode_norm_sq mode_sq_summable from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyMomentum
open private exteriorWhiteAmplitude_valid exteriorWhiteAmplitude_pair
  from QG.Scalar.Measurements.Area.Exterior.Commutant

private theorem rowDifference_norm_sq (d f : WhiteRadialLp) (D F : ℝ → ℝ)
    (hD : (d : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure] fun p => D p.val)
    (hF : (f : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure] fun p => F p.val)
    (hE : IntegrableOn (fun p => (1+p)*(D p-F p)^2) (Ioi 0)) :
    ‖d-f‖^2 ≤ ∫ p in Ioi (0 : ℝ), (1+p)*(D p-F p)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_subtype_comap measurableSet_Ioi (fun p => (1+p)*(D p-F p)^2)]
  have hMap : Integrable (fun p : ℝ => (1+p)*(D p-F p)^2)
      (Measure.map Subtype.val areaRadialMeasure) := by
    rw [map_comap_subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))]
    exact hE
  have hI : Integrable (fun p : Ioi (0 : ℝ) => (1+p.val)*(D p.val-F p.val)^2)
      areaRadialMeasure :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrable_map_iff.mp hMap
  apply integral_mono_ae (L2.integrable_inner (d-f) (d-f)) hI
  filter_upwards [Lp.coeFn_sub d f, hD, hF] with p hp hd hf
  rw [hp]
  simp only [Pi.sub_apply, hd, hf, RCLike.inner_apply, RCLike.conj_to_real, ← pow_two]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right p.property.le : (1 : ℝ) ≤ 1+p.val) (sq_nonneg (D p.val-F p.val))

/-- The individual exterior witness with its exact row values, orthogonality,
and Hilbert norm bound. Both white slots share the same constant. -/
theorem exists_infraredResidual_whiteWitness (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (c : Constants) (I : Band) (imag : Bool) (M : ℕ) (K : ℝ),
      2*I.B+|2*I.center| ≤ R → 400 ≤ K → ∀ q : realFrameSpace,
      let β := Real.exp (-K+2*Real.sqrt K)
      ∃ v : realFrameSpace, (∀ j, (whiteRadialEquiv v j : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure]
        fun p => correctedPacket R (whiteSlotOdd imag j) (exteriorCorrectionOrder M j)
          (infraredResidualRep β M q j) p.val) ∧
        (∀ Y : Profile, ∀ hY : smoothList Y I.range,
          ⟪whiteScreenInclusion v, measuredWhiteScreen c hY imag⟫_ℂ = 0) ∧
        ‖v-whiteInfraredResidual β M q‖ ≤
          C * Real.exp (-(9/10)*(M : ℝ)*K) * ‖whiteInfraredResidual β M q‖ := by
  obtain ⟨C, hC, hBound⟩ := infraredResidual_correction_bound R hR
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro c I imag M K hRI hK q β
  let f (j : ModeIndex) := infraredResidualRep β M q j
  let D (j : ModeIndex) := correctedPacket R (whiteSlotOdd imag j) (exteriorCorrectionOrder M j) (f j)
  let a := whiteInfraredResidual β M q
  have hMeas (j : ModeIndex) : Measurable (f j) := radialCutRep_measurable _ _
  have hLp (j : ModeIndex) : MemLp (f j) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    radialCutRep_memLp _ _
  have hS (j : ModeIndex) (p : ℝ) (_ : p ∈ Ioi (0 : ℝ)) (hp : β < p) : f j p = 0 :=
    radialCutRep_outside _ hp
  have hD (j : ModeIndex) :
      MemLp (fun p : Ioi (0 : ℝ) => D j p.val) 2 areaRadialMeasure := by
    have h := correctedPacket_memLp R hR (whiteSlotOdd imag j) (exteriorCorrectionOrder M j)
      (hMeas j) (hLp j) (hS j)
    rwa [← map_comap_subtype_coe measurableSet_Ioi,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).memLp_map_measure_iff] at h
  let d (j : ModeIndex) : WhiteRadialLp := (hD j).toLp _
  have hd (j : ModeIndex) : (d j : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure]
      fun p => D j p.val := (hD j).coeFn_toLp
  have hf (j : ModeIndex) : (whiteRadialEquiv a j : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure]
      fun p => f j p.val := by
    have h := radialCutRep_ae β (whiteRadialEquiv a j)
    rw [← whiteInfraredCut_coordinate, whiteInfraredCut_residual] at h
    exact h.symm
  let gain := Real.exp (-(9/10)*(M : ℝ)*K)
  have hDiff (j : ModeIndex) : ‖d j-whiteRadialEquiv a j‖^2 ≤
      C * (gain * ‖whiteRadialEquiv a j‖)^2 := by
    have h := hBound K imag M q j hK
    exact (rowDifference_norm_sq _ _ _ _ (hd j) (hf j) h.1).trans h.2
  have hNorm (j : ModeIndex) : ‖d j‖^2 ≤ (2 * (C * gain^2 + 1)) * ‖whiteRadialEquiv a j‖^2 := by
    have hdif := hDiff j
    have htri := norm_add_le (d j-whiteRadialEquiv a j) (whiteRadialEquiv a j)
    rw [sub_add_cancel] at htri
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h₂ := sq_nonneg (‖d j-whiteRadialEquiv a j‖-‖whiteRadialEquiv a j‖)
    calc
      _ ≤ 2 * (‖d j-whiteRadialEquiv a j‖^2 + ‖whiteRadialEquiv a j‖^2) := by
        nlinarith only [hsq, h₂]
      _ ≤ 2 * (C * (gain * ‖whiteRadialEquiv a j‖)^2 + ‖whiteRadialEquiv a j‖^2) := by
        gcongr
      _ = _ := by ring
  let u : WhiteRadialCoordinates := ⟨d, by
    apply memℓp_gen (p := 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact ((mode_sq_summable (whiteRadialEquiv a)).mul_left _).of_nonneg_of_le
      (fun _ => sq_nonneg _) hNorm⟩
  let v := whiteRadialEquiv.symm u
  have hRow (j : ModeIndex) : (whiteRadialEquiv v j : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure]
      fun p => D j p.val := by
    rw [show whiteRadialEquiv v = u from whiteRadialEquiv.apply_symm_apply u]
    exact hd j
  have hu (j : ModeIndex) : (areaEnclosureScreenCoordinates 0 (whiteScreenInclusion v) j :
      Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p => whiteSlotAxis j * (D j p.val : ℂ) := by
    filter_upwards [whiteRadial_screen v j, hRow j] with p hp hr
    rw [hp, ← whiteRadialEquiv_apply, hr]
  refine ⟨v, hRow, fun _ hY => correctedScreen_white_inner_zero c I imag M hR hRI f hMeas hLp hS _ hu hY, ?_⟩
  change ‖v-a‖ ≤ Real.sqrt C * gain * ‖a‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖v-a‖^2 = ‖whiteRadialEquiv (v-a)‖^2 :=
      (congrArg (fun x : ℝ => x^2) (whiteRadialEquiv.norm_map (v-a))).symm
    _ = ∑' j, ‖d j-whiteRadialEquiv a j‖^2 := by
      rw [map_sub, show whiteRadialEquiv v = u from whiteRadialEquiv.apply_symm_apply u]
      exact mode_norm_sq (u-whiteRadialEquiv a)
    _ ≤ ∑' j, (C * gain^2) * ‖whiteRadialEquiv a j‖^2 := by
      exact (mode_sq_summable (u-whiteRadialEquiv a)).tsum_le_tsum
        (fun j => (hDiff j).trans_eq (by ring))
        ((mode_sq_summable (whiteRadialEquiv a)).mul_left _)
    _ = (C * gain^2) * ‖whiteRadialEquiv a‖^2 := by
      rw [tsum_mul_left]
      exact congrArg (fun x : ℝ => (C * gain^2) * x) (mode_norm_sq (whiteRadialEquiv a)).symm
    _ = (C * gain^2) * ‖a‖^2 :=
      congrArg (fun x : ℝ => (C * gain^2) * x^2) (whiteRadialEquiv.norm_map a)
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hC.le]

/-- On either real white slot, the corrected infrared residual is a genuine
original Weyl label. Angular summability comes from the uniform row cost. -/
theorem exists_infraredResidual_whiteWeyl {c : Constants} {X : Realized c}
    {e : QG.Canonical.Background X} {I : Band} {H : Harmonics} (w : Field X) (F : FlatInverse e H I)
    (hF : F.inverse = (markedModeInverse c I).inverse) (S : Set Species) {L : ℝ} (hL : 0 < L)
    (imag : Bool) (M : ℕ) {R K : ℝ} (hR : 0 ≤ R) (hRI : 2*I.B+|2*I.center| ≤ R) (hK : 400 ≤ K)
    (q : realFrameSpace) :
    let β := Real.exp (-K+2*Real.sqrt K)
    ∃ v : realFrameSpace, (∀ j, (whiteRadialEquiv v j : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure]
      fun p => correctedPacket R (whiteSlotOdd imag j) (exteriorCorrectionOrder M j)
        (infraredResidualRep β M q j) p.val) ∧
      unitaryOp (w.W (dilate L (exteriorWhiteAmplitude imag (whiteScreenInclusion v)))) ∈
        commutant (intervalAlgebra w F S L) := by
  obtain ⟨_, _, hWitness⟩ := exists_infraredResidual_whiteWitness R hR
  obtain ⟨v, hv, hOrth, _⟩ := hWitness c I imag M K hRI hK q
  refine ⟨v, hv, areaExteriorWeyl_mem_commutant w F S hL (exteriorWhiteAmplitude_valid imag _) ?_⟩
  intro Y _ hY
  rw [QG.Canonical.Null.FlatInverse.test, hF]
  exact exteriorWhiteAmplitude_pair c hY imag _ (frameRep_real v) (hOrth Y hY)

end QG.Scalar.Measurements.Area.Exterior
