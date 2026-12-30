import QG.Scalar.Measurements.Area.Exterior.Commutant

/-! Real radial coordinates of the physical white frame. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Evaporation.TerminalPhysicalReflection
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Area.Exterior

set_option maxHeartbeats 1000000

open private dialScreenPoint dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private mode_norm_sq mode_sq_summable from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyMomentum
open private readCoordinate readCoordinate_mate readCoordinate_congr angularParity_values
  from QG.Scalar.Measurements.Area.Exterior.White
open private screen_realSection_of_axis from QG.Scalar.Measurements.Area.Exterior.Commutant

/-- The real physical radius coordinate has Lebesgue measure `dp`. -/
abbrev WhiteRadialLp := Lp ℝ 2 areaRadialMeasure

/-- The radial coordinates over all scalar and tensor polarities. -/
abbrev WhiteRadialCoordinates := lp (fun _ : ModeIndex => WhiteRadialLp) 2

/-- Regard a real frame as a screen point while retaining its actual Cartesian amplitude. -/
def whiteScreenInclusion : realFrameSpace →ₗᵢ[ℝ] dialScreen where
  toFun u := ⟨u, (frameRep_real u).1.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private def complexWhiteRow (j : ModeIndex) : realFrameSpace →L[ℝ] AreaRadialLp :=
  (((lp.evalCLM ℂ (fun _ : ModeIndex => AreaRadialLp) 2 j).comp
    (areaEnclosureScreenCoordinates 0).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ).comp
    whiteScreenInclusion.toContinuousLinearMap

private def phaseRead (j : ModeIndex) : ℂ →L[ℝ] ℝ :=
  if angularParity j = 1 then -Complex.imCLM else Complex.reCLM

private theorem whiteSlotAxis_norm (j : ModeIndex) : ‖whiteSlotAxis j‖ = 1 := by
  unfold whiteSlotAxis
  split <;> simp

private theorem phaseRead_axis (j : ModeIndex) (x : ℝ) : phaseRead j (whiteSlotAxis j * (x : ℂ)) = x := by
  by_cases hj : angularParity j = 1 <;>
    simp [phaseRead, whiteSlotAxis, hj, Complex.mul_im]

private theorem phaseRead_fixed (j : ModeIndex) {z : ℂ} (hz : z = -(angularParity j : ℂ) * conj z) :
    z = whiteSlotAxis j * (phaseRead j z : ℂ) := by
  rcases angularParity_values j with hj | hj
  · have h : z.re = 0 := by
      have h := congrArg Complex.re hz
      simp [hj] at h
      linarith
    apply Complex.ext <;> simp [whiteSlotAxis,phaseRead,hj,h,Complex.mul_re,Complex.mul_im]
  · have h : z.im = 0 := by
      have h := congrArg Complex.im hz
      simp [hj] at h
      linarith
    apply Complex.ext <;> norm_num [whiteSlotAxis,phaseRead,hj,h]

/-- The physical coefficient `q=p*w` for a fixed angular row, in `dp`. -/
def whiteRadial (j : ModeIndex) : realFrameSpace →L[ℝ] WhiteRadialLp :=
  ((phaseRead j).compLpL 2 areaRadialMeasure).comp (complexWhiteRow j)

theorem whiteRadial_apply_ae (u : realFrameSpace) (j : ModeIndex) :
    (whiteRadial j u : Ioi (0 : ℝ) → ℝ) =ᵐ[areaRadialMeasure] fun p =>
      (conj (whiteSlotAxis j) * areaEnclosureScreenCoordinates 0 (whiteScreenInclusion u) j p).re := by
  filter_upwards [(phaseRead j).coeFn_compLp (complexWhiteRow j u)] with p hp
  rw [show whiteRadial j u p = phaseRead j (complexWhiteRow j u p) from hp]
  change phaseRead j (areaEnclosureScreenCoordinates 0 (whiteScreenInclusion u) j p) = _
  by_cases hj : angularParity j = 1 <;>
    simp [whiteSlotAxis, phaseRead, hj, Complex.mul_re]

/-- The complete screen rows of a real frame are on their actual unit axes. -/
theorem whiteRadial_screen (u : realFrameSpace) (j : ModeIndex) :
    (areaEnclosureScreenCoordinates 0 (whiteScreenInclusion u) j : Ioi (0 : ℝ) → ℂ)
      =ᵐ[areaRadialMeasure] fun p => whiteSlotAxis j * (whiteRadial j u p : ℂ) := by
  let f := frameRep (u : RealFrameAmbient)
  have hf : Amplitude f := (frameRep_real u).1
  have hScreen : dialScreenPoint f hf = whiteScreenInclusion u := Subtype.ext (dialScreen_rep (whiteScreenInclusion u))
  have hm := readCoordinate_mate hf j
  rw [readCoordinate_congr (mate_valid hf) hf (frameRep_real u).2 j] at hm
  have hRead : (fun p => readCoordinate hf j p) = (fun p => complexWhiteRow j u p) := by
    unfold readCoordinate complexWhiteRow
    rw [hScreen]
    rfl
  simp_rw [hRead] at hm
  filter_upwards [hm, (phaseRead j).coeFn_compLp (complexWhiteRow j u)] with p hp hRad
  change complexWhiteRow j u p = whiteSlotAxis j * (whiteRadial j u p : ℂ)
  exact (phaseRead_fixed j hp).trans (by rw [show whiteRadial j u p = _ from hRad])

private theorem whiteRadial_norm (u : realFrameSpace) (j : ModeIndex) :
    ‖whiteRadial j u‖ = ‖areaEnclosureScreenCoordinates 0 (whiteScreenInclusion u) j‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [whiteRadial_screen u j] with p hp
  rw [hp,norm_mul,whiteSlotAxis_norm,one_mul,Complex.norm_real]

private def whiteRowsOf (u : realFrameSpace) : WhiteRadialCoordinates :=
  ⟨fun j => whiteRadial j u, by
    apply memℓp_gen (p := 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, whiteRadial_norm]
    exact mode_sq_summable (areaEnclosureScreenCoordinates 0 (whiteScreenInclusion u))⟩

private theorem whiteRowsOf_norm (u : realFrameSpace) : ‖whiteRowsOf u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖whiteRowsOf u‖^2 = ∑' j, ‖whiteRadial j u‖^2 := mode_norm_sq (whiteRowsOf u)
    _ = ∑' j, ‖areaEnclosureScreenCoordinates 0 (whiteScreenInclusion u) j‖^2 := by
      simp only [whiteRadial_norm]
    _ = ‖areaEnclosureScreenCoordinates 0 (whiteScreenInclusion u)‖^2 :=
      (mode_norm_sq (areaEnclosureScreenCoordinates 0 (whiteScreenInclusion u))).symm
    _ = ‖whiteScreenInclusion u‖^2 :=
      congrArg (fun x : ℝ => x^2) ((areaEnclosureScreenCoordinates 0).norm_map _)
    _ = ‖u‖^2 := congrArg (fun x : ℝ => x^2) (whiteScreenInclusion.norm_map u)

private def whiteRows : realFrameSpace →ₗᵢ[ℝ] WhiteRadialCoordinates where
  toFun := whiteRowsOf
  map_add' u v := lp.ext (funext fun j => (whiteRadial j).map_add u v)
  map_smul' r u := lp.ext (funext fun j => (whiteRadial j).map_smul r u)
  norm_map' := whiteRowsOf_norm

private def axisWrite (j : ModeIndex) : ℝ →L[ℝ] ℂ := whiteSlotAxis j • Complex.ofRealCLM

private theorem axisWrite_norm (j : ModeIndex) (f : WhiteRadialLp) :
    ‖(axisWrite j).compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [(axisWrite j).coeFn_compLp f] with p hp
  rw [hp]
  change ‖whiteSlotAxis j * (f p : ℂ)‖ = _
  rw [norm_mul,whiteSlotAxis_norm,one_mul,Complex.norm_real]

private theorem whiteRows_surjective : Function.Surjective whiteRows := by
  intro (w : WhiteRadialCoordinates)
  let U : AreaScreenCoordinates := ⟨fun j => (axisWrite j).compLp (w j), by
    apply memℓp_gen (p := 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, axisWrite_norm]
    exact mode_sq_summable w⟩
  let v := (areaEnclosureScreenCoordinates 0).symm U
  have hv (j : ModeIndex) : (areaEnclosureScreenCoordinates 0 v j : Ioi (0 : ℝ) → ℂ)
      =ᵐ[areaRadialMeasure] fun p => whiteSlotAxis j * (w j p : ℂ) := by
    unfold v
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (axisWrite j).coeFn_compLp' (w j)
  have hReal := screen_realSection_of_axis v (fun j p => w j p) hv
  let u := realFrameOfAmp (frameRep (v : RealFrameAmbient)) hReal
  have hU : whiteScreenInclusion u = v := by
    apply Subtype.ext
    exact frameRep_ext (realFrameOfAmp_rep (frameRep (v : RealFrameAmbient)) hReal)
  refine ⟨u,lp.ext (funext fun j => Lp.ext ?_)⟩
  have hRead := whiteRadial_apply_ae u j
  rw [hU] at hRead
  filter_upwards [hRead,hv j] with p hp hp'
  have hA : conj (whiteSlotAxis j)*whiteSlotAxis j = 1 := by
    by_cases hj : angularParity j = 1 <;> simp [whiteSlotAxis,hj,← pow_two,Complex.I_sq]
  change whiteRadial j u p = w j p
  rw [hp,hp',← mul_assoc,hA,one_mul,Complex.ofReal_re]

/-- Exact `L²(dp)` decomposition of the real Cartesian white frame. -/
def whiteRadialEquiv : realFrameSpace ≃ₗᵢ[ℝ] WhiteRadialCoordinates :=
  LinearIsometryEquiv.ofSurjective whiteRows whiteRows_surjective

theorem whiteRadialEquiv_apply (u : realFrameSpace) (j : ModeIndex) :
    whiteRadialEquiv u j = whiteRadial j u := rfl

theorem whiteRadial_norm_sq (u : realFrameSpace) : ‖u‖^2 = ∑' j, ‖whiteRadial j u‖^2 := by
  exact (congrArg (fun x : ℝ => x^2) (whiteRadialEquiv.norm_map u)).symm.trans
    (mode_norm_sq (whiteRadialEquiv u))

end QG.Scalar.Measurements.Area.Exterior
