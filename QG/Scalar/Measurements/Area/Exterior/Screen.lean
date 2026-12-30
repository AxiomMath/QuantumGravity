import QG.Scalar.Measurements.Area.Exterior.Pair

/-! Construct an actual screened label from a finitely supported white input. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Scalar.Barriers QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Synthesis
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Area.Exterior

open private bounded_radial_integrable radialBudget_integrable from QG.Scalar.Measurements.Area.Exterior.Mask
open private slotResidual_measurable from QG.Scalar.Measurements.Area.Exterior.Line
open private interiorPiece from QG.Scalar.Measurements.Area.Exterior.Cutoff
open private transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private transform1_zero from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem correctedPacket_zero (R : ℝ) (odd : Bool) (n : ℕ) :
    correctedPacket R odd n 0 = 0 := by
  have h (x : ℝ) : (fun p => Real.sqrt p*(0 : ℝ → ℝ) p) x = 0 := by simp
  have h' : (fun p => Real.sqrt p*(0 : ℝ → ℝ) p) = 0 := funext h
  have hs : slotResidual odd n 0 = 0 := by funext x; simp [slotResidual]
  have hc : compactCorrection R 0 = 0 := by funext x; simp [compactCorrection, interiorPiece]
  funext p
  unfold correctedPacket
  rw [h', hs, hc]
  simp [lineCorrection, fourierSlot, transform1_zero]

private theorem correctedPacket_memLp (R : ℝ) (hR : 0 ≤ R) (odd : Bool) (n : ℕ) {B : ℝ} {q : ℝ → ℝ}
    (hq : Measurable q) (hqL : MemLp q 2 (volume.restrict (Ioi 0))) (hqS : ∀ p ∈ Ioi 0, B < p → q p = 0) :
    MemLp (correctedPacket R odd n q) 2 (volume.restrict (Ioi 0)) := by
  let f (p : ℝ) := Real.sqrt p*q p
  let s := slotResidual odd n f
  let h := compactCorrection R s
  let d := correctedPacket R odd n q
  have hW := radialBudget_integrable R n hqL hqS
  have hMeas : Measurable s := slotResidual_measurable odd n (Real.continuous_sqrt.measurable.mul hq)
  have hI : Integrable h := compactCorrection_integrable hMeas (fun _ hx => slotResidual_bound odd n hx hW)
  have hFourier : Continuous (fourierSlot odd h) :=
    (slotProjection odd).continuous.comp (Complex.continuous_conj.comp (transform1_of_integrable_continuous hI))
  have hLc : Measurable (lineCorrection odd h) := by unfold lineCorrection; fun_prop
  have hD : Measurable d := hq.sub hLc
  obtain ⟨C,_,hB⟩ := correctedPacket_weighted_bound R hR
  obtain ⟨hG,_⟩ := hB odd n n q hq (bounded_radial_integrable hqL hqS Real.continuous_sqrt) hW (Or.inl rfl)
  have hDiff : MemLp (fun p => d p-q p) 2 (volume.restrict (Ioi 0)) := by
    apply (memLp_two_iff_integrable_sq_norm (hD.sub hq).aestronglyMeasurable).mpr
    apply Integrable.mono' hG ((hD.sub hq).aestronglyMeasurable.norm.pow 2)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hp₀ := (show 0 < p from hp).le
    change ‖‖d p-q p‖^2‖ ≤ (1+p)*(d p-q p)^2
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    have hP : (1 : ℝ) ≤ 1+p := le_add_of_nonneg_right hp₀
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (sq_nonneg (d p-q p))
  have hEq (p : ℝ) : d p = (fun p => d p-q p) p + q p := (sub_add_cancel _ _).symm
  change MemLp d 2 (volume.restrict (Ioi 0))
  rw [funext hEq]
  exact hDiff.add hqL

/-- Every finitely supported angular input has a screened realization of
its corrected rows, with orthogonality to the chosen real white test slot. -/
theorem exists_correctedScreen (c : Constants) (I : Band) (imag : Bool) (M : ℕ)
    {R B : ℝ} (hR : 0 ≤ R) (hRI : 2*I.B+|2*I.center| ≤ R) (q : ModeIndex → ℝ → ℝ)
    (hq : ∀ j, Measurable (q j)) (hqL : ∀ j, MemLp (q j) 2 (volume.restrict (Ioi 0)))
    (hqS : ∀ j p, p ∈ Ioi 0 → B < p → q j p = 0) (hqF : (Function.support q).Finite) :
    ∃ u : dialScreen, (∀ j,
      (areaEnclosureScreenCoordinates 0 u j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p =>
        whiteSlotAxis j * (correctedPacket R (whiteSlotOdd imag j) (exteriorCorrectionOrder M j) (q j) p.val : ℂ)) ∧
      ∀ Y : Profile, ∀ hY : smoothList Y I.range, ⟪u, measuredWhiteScreen c hY imag⟫_ℂ = 0 := by
  classical
  let d (j : ModeIndex) := correctedPacket R (whiteSlotOdd imag j) (exteriorCorrectionOrder M j) (q j)
  let w (j : ModeIndex) (p : Ioi (0 : ℝ)) := whiteSlotAxis j * (d j p.val : ℂ)
  have hW (j : ModeIndex) : MemLp (w j) 2 areaRadialMeasure := by
    have hL := correctedPacket_memLp R hR (whiteSlotOdd imag j) (exteriorCorrectionOrder M j) (hq j) (hqL j) (hqS j)
    rw [← map_comap_subtype_coe measurableSet_Ioi,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).memLp_map_measure_iff] at hL
    exact (Complex.ofRealCLM.comp_memLp' hL).const_smul (whiteSlotAxis j)
  let v (j : ModeIndex) : AreaRadialLp := (hW j).toLp (w j)
  have hV (j : ModeIndex) (hj : q j = 0) : v j = 0 := by
    apply Lp.ext
    filter_upwards [(hW j).coeFn_toLp, Lp.coeFn_zero ℂ 2 areaRadialMeasure] with p hp hz
    rw [hp,hz]
    simp [w,d,hj,correctedPacket_zero]
  have hFin : (Function.support (fun j => ‖v j‖^((2 : ℝ≥0∞).toReal))).Finite :=
    hqF.subset (fun j hj => by
      rw [Function.mem_support] at hj ⊢
      exact fun hz => hj (by simp [hV j hz]))
  let u := (areaEnclosureScreenCoordinates 0).symm ⟨v,memℓp_gen (summable_of_hasFiniteSupport hFin)⟩
  have hu (j : ModeIndex) : (areaEnclosureScreenCoordinates 0 u j : Ioi (0 : ℝ) → ℂ)
      =ᵐ[areaRadialMeasure] w j := by
    unfold u
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (hW j).coeFn_toLp
  exact ⟨u,hu,fun _ hY => correctedScreen_white_inner_zero c I imag M hR hRI q hq hqL hqS u hu hY⟩

end QG.Scalar.Measurements.Area.Exterior
