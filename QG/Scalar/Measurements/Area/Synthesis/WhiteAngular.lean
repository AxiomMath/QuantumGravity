import QG.Scalar.Measurements.Area.Synthesis.Projection
import QG.Scalar.Measurements.Area.Synthesis.WhiteCoordinates
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz

/-! The ordinary white coordinate retains the projected angular order
in both real slots. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Scalar.Barriers QG.Scalar.Laboratory QG.Scalar.Records
open QG.Scalar.Evaporation.TerminalPhysicalReflection QG.Scalar.Evaporation.TerminalAngularTranslation
open QG.Scalar.Scattering
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

open private dialScreenPoint dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private ae_radius_section from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenCoordinates
open private tip_polar_ac from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private tipChart_factor tipFactor tipFactor_ne_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private polarPoint polarPoint_measurePreserving from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private rowInner from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyModes
open private realPart_real imagPart_real
  from QG.Scalar.Measurements.Area.Synthesis.WhiteCoordinates
open private inverseScreen from QG.Scalar.Measurements.Area.Synthesis.Projection

private def rawAngular (f : Amp) (j : ModeIndex) (p : Ioi (0 : ℝ)) : ℂ :=
  ∫ n : Angle, ∑ i, (angularFiber modes j n.val i : ℂ) * f (polarPoint (n,p)) i ∂solid

private theorem rawAngular_congr {f g : Amp} (h : f =ᵐ[volume] g) (j : ModeIndex) :
    rawAngular f j =ᵐ[areaRadialMeasure] rawAngular g j := by
  have he := tip_polar_ac.ae_eq (polarPoint_measurePreserving.quasiMeasurePreserving.ae_eq_comp h)
  have hp := ae_radius_section he
  filter_upwards [hp] with p h'
  apply integral_congr_ae
  filter_upwards [h'] with n hn
  change f (polarPoint (n,p)) = g (polarPoint (n,p)) at hn
  simp only [hn]

private def poleAngle : Angle := ⟨axis 0, mem_sphere_zero_iff_norm.mpr (by simp [axis, PiLp.norm_single])⟩

private theorem rawAngular_read (t : ℝ) {f : Amp} (hf : Amplitude f) (j : ModeIndex) :
    ((areaEnclosureScreenCoordinates t (dialScreenPoint f hf) j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ)
      =ᵐ[areaRadialMeasure] fun p => tipFactor t (poleAngle,p) * rawAngular f j p := by
  have hRep : frameRep (dialScreenPoint f hf : RealFrameAmbient) =ᵐ[volume] f :=
    frameRep_ampLp hf
  filter_upwards [areaEnclosureScreenCoordinates_apply_ae t (dialScreenPoint f hf) j,
    rawAngular_congr hRep j] with p hC hR
  rw [hC, ← hR, solidModeCoefficient, rawAngular, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [tipChart_factor, inner_smul_right, rowInner]
    rfl

private theorem highCoord_iff (t : ℝ) {f : Amp} (hf : Amplitude f) (j : ModeIndex) :
    areaEnclosureScreenCoordinates t (dialScreenPoint f hf) j = 0 ↔
      ∀ᵐ p ∂areaRadialMeasure, rawAngular f j p = 0 := by
  constructor
  · intro h
    have hRead := rawAngular_read t hf j
    rw [h] at hRead
    filter_upwards [hRead, Lp.coeFn_zero ℂ 2 areaRadialMeasure] with p hp hz
    exact (mul_eq_zero.mp (hp.symm.trans hz)).resolve_left (tipFactor_ne_zero _ _)
  · intro h
    apply Lp.ext
    filter_upwards [rawAngular_read t hf j, h, Lp.coeFn_zero ℂ 2 areaRadialMeasure] with p hp h0 hz
    rw [hp, h0, mul_zero, hz]
    rfl

private theorem rawAngular_rotate (f : Amp) (j : ModeIndex) (p : Ioi (0 : ℝ)) :
    rawAngular (rotateScalar f) j p =
      (if j.type = .scalar then Complex.I else 1) * rawAngular f j p := by
  rw [rawAngular, rawAngular, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : j.type = .scalar <;> cases i <;>
      simp [rotateScalar, undoScalar, signAmp, angularFiber, hi, sc, mul_left_comm]

private def antipode : Angle → Angle :=
  angleIsometry (LinearIsometryEquiv.neg ℝ (E := Space3))

private theorem antipode_preserving : MeasurePreserving antipode solid solid := by
  have h : MeasurePreserving antipode phaseTwo phaseTwo := angleIsometry_measurePreserving _
  let a := ENNReal.ofReal (32 * Real.pi ^ 2)⁻¹
  have ha : a ≠ 0 := ENNReal.ofReal_pos.mpr (by positivity) |>.ne'
  have ht : a ≠ ∞ := ENNReal.ofReal_ne_top
  have he := h.map_eq
  change Measure.map antipode (a • solid) = a • solid at he
  rw [Measure.map_smul _ h.measurable.aemeasurable] at he
  refine ⟨h.measurable, ?_⟩
  simpa only [smul_smul, ENNReal.inv_mul_cancel ha ht, one_smul] using
    congrArg (fun μ : Measure Angle => a⁻¹ • μ) he

private theorem antipode_injective : Function.Injective antipode := by
  intro n m h
  apply Subtype.ext
  have he : -n.val = -m.val := congrArg Subtype.val h
  exact neg_injective he

private theorem rawAngular_mate (f : Amp) (j : ModeIndex) (p : Ioi (0 : ℝ)) :
    rawAngular (realMate f) j p = (angularParity j : ℂ) * conj (rawAngular f j p) := by
  rw [rawAngular, rawAngular, ← integral_conj, ← integral_const_mul]
  rw [← antipode_preserving.integral_comp
    (antipode_preserving.measurable.measurableEmbedding antipode_injective)]
  apply integral_congr_ae
  exact Eventually.of_forall fun n => by
    change (∑ i, (angularFiber modes j (-n.val) i : ℂ) *
      conj (f (-(p.val • -n.val)) i)) =
      (angularParity j : ℂ) * conj (∑ i, (angularFiber modes j n.val i : ℂ) * f (polarPoint (n,p)) i)
    simp only [angularFiber_neg, Complex.ofReal_mul, map_sum, map_mul, Complex.conj_ofReal,
      smul_neg, neg_neg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc]
    rfl

private theorem point_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    dialScreenPoint (f + g) (amplitude_add hf hg) = dialScreenPoint f hf + dialScreenPoint g hg :=
  Subtype.ext (ampLp_add hf hg)

private theorem point_smul (z : ℂ) {f : Amp} (hf : Amplitude f) :
    dialScreenPoint (z • f) (amplitude_smul z hf) = z • dialScreenPoint f hf :=
  Subtype.ext (ampLp_smul z hf)

/-- Scalar rotation and reflected conjugation preserve angular order in
both real frame coordinates used by the ordinary white monomial. -/
theorem whiteCoordinates_high (t : ℝ) {f : Amp} (hf : Amplitude f) (j : ModeIndex)
    (hzero : areaEnclosureScreenCoordinates t (dialScreenPoint f hf) j = 0) :
    areaEnclosureScreenCoordinates t
      (dialScreenPoint (frameRep (whiteReal f hf)) (frameRep_real (whiteReal f hf)).1) j = 0 ∧
    areaEnclosureScreenCoordinates t
      (dialScreenPoint (frameRep (whiteImag f hf)) (frameRep_real (whiteImag f hf)).1) j = 0 := by
  have hR := (highCoord_iff t hf j).mp hzero
  have hrot : ∀ᵐ p ∂areaRadialMeasure, rawAngular (rotateScalar f) j p = 0 := by
    filter_upwards [hR] with p hp
    rw [rawAngular_rotate, hp, mul_zero]
  have hmate : ∀ᵐ p ∂areaRadialMeasure, rawAngular (realMate (rotateScalar f)) j p = 0 := by
    filter_upwards [hrot] with p hp
    rw [rawAngular_mate, hp, map_zero, mul_zero]
  have hw := rotate_valid hf
  have hr := (highCoord_iff t hw j).mpr hrot
  have hm := (highCoord_iff t (mate_valid hw) j).mpr hmate
  have hRe₀ : Amplitude ((1 / 2 : ℂ) • (rotateScalar f + realMate (rotateScalar f))) :=
    amplitude_smul _ (amplitude_add hw (mate_valid hw))
  have hIm₀ : Amplitude ((-Complex.I / 2) •
      (rotateScalar f + (-1 : ℂ) • realMate (rotateScalar f))) :=
    amplitude_smul _ (amplitude_add hw (amplitude_smul _ (mate_valid hw)))
  have hRe : areaEnclosureScreenCoordinates t (dialScreenPoint _ hRe₀) j = 0 := by
    rw [point_smul (1/2 : ℂ) (amplitude_add hw (mate_valid hw)), point_add hw (mate_valid hw),
      map_smul, map_add, lp.coeFn_smul, lp.coeFn_add]
    simp [hr, hm]
  have hIm : areaEnclosureScreenCoordinates t (dialScreenPoint _ hIm₀) j = 0 := by
    rw [point_smul (-Complex.I / 2) (amplitude_add hw (amplitude_smul _ (mate_valid hw))),
      point_add hw (amplitude_smul (-1 : ℂ) (mate_valid hw)), point_smul (-1 : ℂ) (mate_valid hw),
      map_smul, map_add, map_smul, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply]
    simp [hr, hm]
  have hRe' := rawAngular_congr (realFrameOfAmp_rep _ (realPart_real hf)) j
  have hIm' := rawAngular_congr (realFrameOfAmp_rep _ (imagPart_real hf)) j
  refine ⟨(highCoord_iff t _ j).mpr ?_, (highCoord_iff t _ j).mpr ?_⟩
  · filter_upwards [hRe', (highCoord_iff t _ j).mp hRe] with p hp hz
    exact hp.trans hz
  · filter_upwards [hIm', (highCoord_iff t _ j).mp hIm] with p hp hz
    exact hp.trans hz

theorem projectedWhiteCoordinates_high (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (T : ℝ) (j : ModeIndex) (hj : T < (j.degree : ℝ)) :
    let f := projectedAmplitude c hY T
    let hf := projectedAmplitude_valid c hY T
    areaEnclosureScreenCoordinates (2*I.center)
      (dialScreenPoint (frameRep (whiteReal f hf)) (frameRep_real (whiteReal f hf)).1) j = 0 ∧
    areaEnclosureScreenCoordinates (2*I.center)
      (dialScreenPoint (frameRep (whiteImag f hf)) (frameRep_real (whiteImag f hf)).1) j = 0 := by
  dsimp only
  apply whiteCoordinates_high
  let v := screenCut (2*I.center) T (inverseScreen c hY)
  have hV : dialScreenPoint (projectedAmplitude c hY T) (projectedAmplitude_valid c hY T) = v :=
    Subtype.ext (dialScreen_rep v)
  rw [hV]
  exact screenCut_high_coordinate _ _ _ _ hj

end QG.Scalar.Measurements.Area.Synthesis
