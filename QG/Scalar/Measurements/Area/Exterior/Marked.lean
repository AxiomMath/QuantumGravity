import QG.Scalar.Measurements.Area.Exterior.Offset
import QG.Scalar.Measurements.Area.Synthesis.WhiteAngular

/-! The physical compact offset in the full marked angular coordinates. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Measurements.Area.Synthesis QG.Scalar.Evaporation.TerminalPhysicalReflection
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Area.Exterior

open private inverseScreen inverseScreen_rep inverseScreen_coordinate
  from QG.Scalar.Measurements.Area.Synthesis.Projection
open private rawAngular rawAngular_read rawAngular_rotate rawAngular_mate poleAngle
  from QG.Scalar.Measurements.Area.Synthesis.WhiteAngular
open private dialScreenPoint dialScreen_rep dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private tipFactor from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private radialWave radialScale from QG.Scalar.Measurements.Area.Traces.Modes
open private offsetProfile_cis_integral offsetProfile_compact from QG.Scalar.Measurements.Area.Exterior.Offset

/-- The compact measured density in the physical offset from the marked tip. -/
def markedOffset (I : Band) (Y : Profile) (j : ModeIndex) : ℝ → ℝ :=
  offsetProfile (2*I.center) (lowerAll j.degree (transformShape Y j))

theorem markedOffset_data (I : Band) {Y : Profile} (hY : smoothList Y I.range) (j : ModeIndex) :
    let R := 2*I.B+|2*I.center|
    let g := markedOffset I Y j
    Integrable g ∧ MemLp g 2 volume ∧ (∀ x ∉ Icc (-R) R, g x = 0) ∧
      (∀ m : ℕ, Integrable (fun x : ℝ => x^m*g x)) ∧
      (∀ m < j.degree, j.type = .scalar → (∫ x : ℝ, x^m*g x) = 0) := by
  dsimp only
  obtain ⟨hu,h₀,hB⟩ := transformed_lowerAll_data hY j
  have hC : Continuous (markedOffset I Y j) := offsetProfile_continuous _ hu.continuous
  have hK : HasCompactSupport (markedOffset I Y j) := offsetProfile_compact _ h₀ hB
  exact ⟨hC.integrable_of_hasCompactSupport hK, hC.memLp_of_hasCompactSupport hK,
    fun _ h => offsetProfile_zero_outside _ h₀ hB h,
    fun m => ((continuous_id.pow m).mul hC).integrable_of_hasCompactSupport hK.mul_left,
    fun _ hm hj => markedMode_scalar_offset_moment_zero I hY hj hm⟩

private theorem tipFactor_zero_phase (T : ℝ) (p : Ioi (0 : ℝ)) :
    tipFactor 0 (poleAngle,p) = cis (p.val*T) * tipFactor T (poleAngle,p) := by
  simp only [tipFactor, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, cis]
  rw [mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
  rw [show (-(Complex.I) * (T * p.val : ℝ) + Complex.I * (p.val*T : ℝ) : ℂ) = 0 by push_cast; ring]
  rw [Complex.exp_zero, mul_one]

private theorem transform1_markedOffset (I : Band) {Y : Profile} (hY : smoothList Y I.range)
    (j : ModeIndex) (p : ℝ) :
    transform1 (markedOffset I Y j) p =
      cis (p*(2*I.center)) * transform1 (lowerAll j.degree (transformShape Y j)) (2*p) := by
  let u := lowerAll j.degree (transformShape Y j)
  obtain ⟨hu,_,_⟩ := transformed_lowerAll_data hY j
  rw [transform1_of_integrable (markedOffset_data I hY j).1]
  change (∫ x : ℝ, cis (-p*x)*(offsetProfile (2*I.center) u x : ℂ)) /
    (Real.sqrt (2*Real.pi) : ℂ) = _
  rw [offsetProfile_cis_integral _ _ hu.integrable]
  field_simp [Complex.ofReal_ne_zero.mpr (show Real.sqrt (2*Real.pi) ≠ 0 by positivity)]

/-- The complete inverse has the compact-offset transform in each actual
Cartesian screen coordinate, with physical frequency `p` in measure `dp`. -/
theorem inverseScreen_offset_read (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (j : ModeIndex) :
    ((areaEnclosureScreenCoordinates 0 (inverseScreen c hY) j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ)
      =ᵐ[areaRadialMeasure] fun p =>
        (radialScale c p.val : ℂ) * transform1 (markedOffset I Y j) p.val := by
  let v := inverseScreen c hY
  let f := frameRep (v : RealFrameAmbient)
  have hf : Amplitude f := dialScreen_valid v
  have hV : dialScreenPoint f hf = v := Subtype.ext (dialScreen_rep v)
  have hRead₀ := rawAngular_read 0 hf j
  have hReadT := rawAngular_read (2*I.center) hf j
  rw [hV] at hRead₀ hReadT
  change _ =ᵐ[areaRadialMeasure] _
  filter_upwards [hRead₀,hReadT,modeScreen_coordinate hY c j] with p h₀ hT hCoeff
  rw [h₀, tipFactor_zero_phase, mul_assoc, ← hT, inverseScreen_coordinate c hY j, hCoeff,
    modeCoefficient, radialWave, transform1_markedOffset I hY j]
  ring

end QG.Scalar.Measurements.Area.Exterior
