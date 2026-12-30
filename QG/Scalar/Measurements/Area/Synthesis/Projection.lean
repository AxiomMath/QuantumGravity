import QG.Scalar.Measurements.Area.Traces.Enclosed

/-! Sharp angular and momentum projections on the original Cartesian screen. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Boson
open QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone QG.Spectral QG.Recognition
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

open private dialScreen_valid dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private mode_norm_sq mode_sq_summable from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyMomentum
open private synth rep from QG.Scalar.Measurements.Area.Traces.Modes

private def angularCoordinates (T : ℝ) (u : AreaScreenCoordinates) : AreaScreenCoordinates :=
  ⟨fun j => if (j.degree : ℝ) ≤ T then u j else 0, (lp.memℓp u).norm.mono (by
    intro j
    split
    · exact le_rfl
    · exact (norm_zero).le.trans (norm_nonneg _))⟩

private theorem angularCoordinates_apply (T : ℝ) (u : AreaScreenCoordinates) (j : ModeIndex) :
    angularCoordinates T u j = if (j.degree : ℝ) ≤ T then u j else 0 := rfl

private theorem angularCoordinates_norm_le (T : ℝ) (u : AreaScreenCoordinates) :
    ‖angularCoordinates T u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [mode_norm_sq, mode_norm_sq]
  exact (mode_sq_summable _).tsum_le_tsum (fun j => by
    rw [angularCoordinates_apply]
    split
    · exact le_rfl
    · simp) (mode_sq_summable _)

/-- Keep precisely the original screen rows of degree at most `T`. -/
def angularScreenCut (t T : ℝ) (v : dialScreen) : dialScreen :=
  (areaEnclosureScreenCoordinates t).symm
    (angularCoordinates T (areaEnclosureScreenCoordinates t v))

/-- The original Cartesian screen after the simultaneous angular and
physical momentum cutoffs. -/
def screenCut (t T : ℝ) (v : dialScreen) : dialScreen :=
  areaEnclosureScreenMomentum.P (Iic T) (angularScreenCut t T v)

theorem screenCut_coordinate (t T : ℝ) (v : dialScreen) (j : ModeIndex) :
    ((areaEnclosureScreenCoordinates t (screenCut t T v) j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      (fun p => if (j.degree : ℝ) ≤ T ∧ p.val ≤ T then areaEnclosureScreenCoordinates t v j p else 0) := by
  have h := areaEnclosureScreenCoordinates_mask t (angularScreenCut t T v) (Iic T)
    measurableSet_Iic j
  change ((areaEnclosureScreenCoordinates t (screenCut t T v) j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ)
    =ᵐ[areaRadialMeasure] _ at h
  have hAng : areaEnclosureScreenCoordinates t (angularScreenCut t T v) j =
      if (j.degree : ℝ) ≤ T then areaEnclosureScreenCoordinates t v j else 0 := by
    rw [angularScreenCut, LinearIsometryEquiv.apply_symm_apply, angularCoordinates_apply]
  rw [hAng] at h
  by_cases hj : (j.degree : ℝ) ≤ T
  · rw [ite_eq_left hj] at h
    exact h.trans (Eventually.of_forall fun p => by
      by_cases hp : p.val ≤ T <;> simp [hj, hp])
  · rw [ite_eq_right hj] at h
    filter_upwards [h, Lp.coeFn_zero ℂ 2 areaRadialMeasure] with p hp hz
    change ((0 : AreaRadialLp) : Ioi (0 : ℝ) → ℂ) p = 0 at hz
    by_cases hP : p.val ≤ T
    · rw [hp, indicator_of_mem (show p ∈ Subtype.val ⁻¹' Iic T from hP), hz]
      simp [hj]
    · rw [hp, indicator_of_notMem (show p ∉ Subtype.val ⁻¹' Iic T from hP)]
      simp [hj]

theorem screenCut_high_coordinate (t T : ℝ) (v : dialScreen) (j : ModeIndex)
    (hj : T < (j.degree : ℝ)) : areaEnclosureScreenCoordinates t (screenCut t T v) j = 0 := by
  apply Lp.ext
  filter_upwards [screenCut_coordinate t T v j, Lp.coeFn_zero ℂ 2 areaRadialMeasure] with p hp hz
  rw [hp, hz, ite_eq_right (fun h => hj.not_ge h.1)]
  rfl

theorem screenCut_mask (t T : ℝ) (v : dialScreen) :
    frameRep (screenCut t T v : RealFrameAmbient) =ᵐ[volume]
      {k : Space3 | ‖k‖ ≤ T}.indicator (frameRep (angularScreenCut t T v : RealFrameAmbient)) := by
  rw [screenCut, areaEnclosureScreenMomentum_mask _ measurableSet_Iic]
  exact dialScreenMask_rep (continuous_norm.measurable measurableSet_Iic) _

private theorem momentumCut_norm_le (T : ℝ) (v : dialScreen) :
    ‖areaEnclosureScreenMomentum.P (Iic T) v‖ ≤ ‖v‖ :=
  Events.contract ⟨areaEnclosureScreenMomentum.P, areaEnclosureScreenMomentum.unit,
    areaEnclosureScreenMomentum.symm, areaEnclosureScreenMomentum.inter⟩ measurableSet_Iic v

private theorem screenCut_norm_le (t T : ℝ) (v : dialScreen) :
    ‖screenCut t T v‖ ≤ ‖v‖ := by
  refine (momentumCut_norm_le T _).trans ?_
  rw [angularScreenCut, (areaEnclosureScreenCoordinates t).symm.norm_map,
    ← (areaEnclosureScreenCoordinates t).norm_map v]
  exact angularCoordinates_norm_le _ _

private def inverseScreen (c : Constants) {I : Band} {Y : Profile} (hY : smoothList Y I.range) :
    dialScreen := (inverseScreen_sum c hY).choose

private theorem inverseScreen_rep (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) :
    frameRep (inverseScreen c hY : RealFrameAmbient) =
      (markedModeInverse c I).inverse (transformShape Y) :=
  (inverseScreen_sum c hY).choose_spec.1

private theorem inverseScreen_coordinate (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (j : ModeIndex) :
    areaEnclosureScreenCoordinates (2*I.center) (inverseScreen c hY) j =
      areaEnclosureScreenCoordinates (2*I.center) (modeScreen c I j (transformShape Y j)) j := by
  classical
  let F := areaEnclosureScreenCoordinates (2*I.center)
  let f := (lp.evalCLM ℂ (fun _ : ModeIndex => AreaRadialLp) 2 j).comp F.toLinearIsometry.toContinuousLinearMap
  have h := f.hasSum (inverseScreen_sum c hY).choose_spec.2
  change HasSum (fun i => F (modeScreen c I i (transformShape Y i)) j) (F (inverseScreen c hY) j) at h
  rw [← h.tsum_eq, tsum_eq_single j]
  intro i hi
  change F (F.symm (lp.single 2 i _)) j = 0
  rw [LinearIsometryEquiv.apply_symm_apply, lp.single_apply_ne _ _ _ hi.symm]

/-- The coherent one-body cutoff at angular degree and physical momentum
at most `T`, using exactly the marked Cartesian inverse. -/
def projectedAmplitude (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (T : ℝ) : Amp :=
  frameRep (screenCut (2*I.center) T (inverseScreen c hY) : RealFrameAmbient)

theorem projectedAmplitude_valid (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (T : ℝ) : Amplitude (projectedAmplitude c hY T) :=
  dialScreen_valid _

private theorem frameRep_screen_norm (v : dialScreen) :
    normAmp (frameRep (v : RealFrameAmbient)) = ‖v‖ := by
  rw [← ampLp_norm (dialScreen_valid v), dialScreen_rep]
  rfl

theorem projectedAmplitude_norm_le (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (T : ℝ) :
    normAmp (projectedAmplitude c hY T) ≤
      normAmp ((markedModeInverse c I).inverse (transformShape Y)) := by
  rw [← inverseScreen_rep c hY, projectedAmplitude, frameRep_screen_norm, frameRep_screen_norm]
  exact screenCut_norm_le _ _ _

theorem projectedAmplitude_coordinate (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (T : ℝ) (j : ModeIndex) :
    ((areaEnclosureScreenCoordinates (2*I.center) (screenCut (2*I.center) T
      (inverseScreen c hY)) j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => if (j.degree : ℝ) ≤ T ∧ p.val ≤ T then
        modeCoefficient c j (transformShape Y j) p else 0 := by
  filter_upwards [screenCut_coordinate (2*I.center) T (inverseScreen c hY) j,
    modeScreen_coordinate hY c j] with p hp hf
  rw [hp, inverseScreen_coordinate c hY, hf]

theorem projectedAmplitude_support (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (T : ℝ) :
    ∀ᵐ k ∂volume, T < ‖k‖ → projectedAmplitude c hY T k = 0 := by
  filter_upwards [screenCut_mask (2*I.center) T (inverseScreen c hY)] with k hk hT
  rw [projectedAmplitude, hk, indicator_of_notMem (show k ∉ {k : Space3 | ‖k‖ ≤ T} from hT.not_ge)]

end QG.Scalar.Measurements.Area.Synthesis
