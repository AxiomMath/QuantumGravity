import QG.Scalar.Measurements.Area.Exterior.Marked
import QG.Scalar.Measurements.Area.Exterior.Packet

/-! Both real white components of the complete measured inverse. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Scalar.Barriers QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Measurements.Area.Synthesis QG.Scalar.Evaporation.TerminalPhysicalReflection
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Area.Exterior

open private inverseScreen from QG.Scalar.Measurements.Area.Synthesis.Projection
open private rawAngular_read rawAngular_rotate rawAngular_mate rawAngular_congr point_add point_smul
  from QG.Scalar.Measurements.Area.Synthesis.WhiteAngular
open private realPart imagPart realPart_real imagPart_real
  from QG.Scalar.Measurements.Area.Synthesis.WhiteCoordinates
open private dialScreenPoint dialScreen_rep dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private tipFactor from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private radialScale from QG.Scalar.Measurements.Area.Traces.Modes

private def readCoordinate {f : Amp} (hf : Amplitude f) (j : ModeIndex) : AreaRadialLp :=
  areaEnclosureScreenCoordinates 0 (dialScreenPoint f hf) j

private theorem readCoordinate_congr {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) (j : ModeIndex) : readCoordinate hf j = readCoordinate hg j := by
  apply Lp.ext
  filter_upwards [rawAngular_read 0 hf j, rawAngular_read 0 hg j, rawAngular_congr he j] with p h₁ h₂ h₃
  unfold readCoordinate
  rw [h₁,h₂,h₃]

private theorem readCoordinate_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (j : ModeIndex) :
    readCoordinate (amplitude_add hf hg) j = readCoordinate hf j + readCoordinate hg j := by
  unfold readCoordinate
  rw [point_add hf hg, map_add, lp.coeFn_add, Pi.add_apply]

private theorem readCoordinate_smul (z : ℂ) {f : Amp} (hf : Amplitude f) (j : ModeIndex) :
    readCoordinate (amplitude_smul z hf) j = z • readCoordinate hf j := by
  unfold readCoordinate
  rw [point_smul z hf, map_smul, lp.coeFn_smul, Pi.smul_apply]

private def rotationFactor (j : ModeIndex) : ℂ := if j.type = .scalar then Complex.I else 1

private theorem readCoordinate_rotate {f : Amp} (hf : Amplitude f) (j : ModeIndex) :
    (readCoordinate (rotate_valid hf) j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => rotationFactor j * readCoordinate hf j p := by
  filter_upwards [rawAngular_read 0 hf j, rawAngular_read 0 (rotate_valid hf) j] with p h₁ h₂
  unfold readCoordinate
  rw [h₁,h₂,rawAngular_rotate,rotationFactor]
  ring

private theorem readCoordinate_mate {f : Amp} (hf : Amplitude f) (j : ModeIndex) :
    (readCoordinate (mate_valid hf) j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => -(angularParity j : ℂ) * conj (readCoordinate hf j p) := by
  filter_upwards [rawAngular_read 0 hf j, rawAngular_read 0 (mate_valid hf) j] with p h₁ h₂
  unfold readCoordinate
  rw [h₁,h₂,rawAngular_mate]
  simp only [tipFactor, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  ring

private def partValue (imag : Bool) (j : ModeIndex) (z : ℂ) : ℂ :=
  if imag then (-Complex.I/2)*(z+(angularParity j : ℂ)*conj z)
  else (1/2)*(z-(angularParity j : ℂ)*conj z)

/-- Each white real coefficient lies on this unit complex axis in the
physical screen coordinate at time zero. -/
def whiteSlotAxis (j : ModeIndex) : ℂ := if angularParity j = 1 then -Complex.I else 1

/-- Which real Fourier slot the measured inverse presents to the white test. -/
def whiteSlotOdd (imag : Bool) (j : ModeIndex) : Bool :=
  if angularParity j = 1 then (if j.type = .scalar then imag else !imag)
  else (if j.type = .scalar then !imag else imag)

private def whiteSlotSign (imag : Bool) (j : ModeIndex) : ℝ :=
  if angularParity j = 1 then (if j.type = .scalar ∧ imag = false then -1 else 1)
  else (if j.type ≠ .scalar ∧ imag = true then -1 else 1)

private theorem angularParity_values (j : ModeIndex) : angularParity j = 1 ∨ angularParity j = -1 := by
  unfold angularParity
  rcases neg_one_pow_eq_or ℝ j.degree with h | h <;> split <;> simp [h]

private theorem partValue_eq_slot (imag : Bool) (j : ModeIndex) (z : ℂ) (a : ℝ) :
    partValue imag j (rotationFactor j * ((a : ℂ)*z)) =
      whiteSlotAxis j * ((whiteSlotSign imag j*a*slotProjection (whiteSlotOdd imag j) (conj z) : ℝ) : ℂ) := by
  rcases angularParity_values j with h | h <;> by_cases hs : j.type = .scalar <;> cases imag <;>
    norm_num [partValue, rotationFactor, whiteSlotAxis, whiteSlotSign, whiteSlotOdd, h, hs, slotProjection,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im] <;> ring

private theorem readCoordinate_whiteReal {f : Amp} (hf : Amplitude f) (j : ModeIndex) :
    (readCoordinate (frameRep_real (whiteReal f hf)).1 j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => partValue false j (rotationFactor j * readCoordinate hf j p) := by
  let v := readCoordinate (rotate_valid hf) j
  let w := readCoordinate (mate_valid (rotate_valid hf)) j
  have hR : readCoordinate (frameRep_real (whiteReal f hf)).1 j = (1/2 : ℂ) • (v+w) := by
    have he := readCoordinate_congr (frameRep_real (whiteReal f hf)).1 (realPart_real hf).1
      (realFrameOfAmp_rep _ (realPart_real hf)) j
    rw [he]
    change readCoordinate (amplitude_smul (1/2 : ℂ) (amplitude_add (rotate_valid hf)
      (mate_valid (rotate_valid hf)))) j = _
    rw [readCoordinate_smul _ (amplitude_add (rotate_valid hf) (mate_valid (rotate_valid hf))),
      readCoordinate_add (rotate_valid hf) (mate_valid (rotate_valid hf))]
  rw [hR]
  filter_upwards [Lp.coeFn_smul (1/2 : ℂ) (v+w), Lp.coeFn_add v w,
    readCoordinate_rotate hf j, readCoordinate_mate (rotate_valid hf) j] with p h₁ h₂ h₃ h₄
  have hV : v p = _ := h₃
  have hW : w p = -(angularParity j : ℂ) * conj (v p) := h₄
  change ((1/2 : ℂ) • (v+w) : AreaRadialLp) p = _
  rw [h₁,Pi.smul_apply,h₂,Pi.add_apply,hW,hV]
  simp only [smul_eq_mul, partValue, Bool.false_eq_true, ite_false]
  ring

private theorem readCoordinate_whiteImag {f : Amp} (hf : Amplitude f) (j : ModeIndex) :
    (readCoordinate (frameRep_real (whiteImag f hf)).1 j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => partValue true j (rotationFactor j * readCoordinate hf j p) := by
  let v := readCoordinate (rotate_valid hf) j
  let w := readCoordinate (mate_valid (rotate_valid hf)) j
  have hR : readCoordinate (frameRep_real (whiteImag f hf)).1 j = (-Complex.I/2 : ℂ) • (v+(-1 : ℂ) • w) := by
    have he := readCoordinate_congr (frameRep_real (whiteImag f hf)).1 (imagPart_real hf).1
      (realFrameOfAmp_rep _ (imagPart_real hf)) j
    rw [he]
    change readCoordinate (amplitude_smul (-Complex.I/2) (amplitude_add (rotate_valid hf)
      (amplitude_smul (-1 : ℂ) (mate_valid (rotate_valid hf))))) j = _
    rw [readCoordinate_smul _ (amplitude_add (rotate_valid hf)
        (amplitude_smul (-1 : ℂ) (mate_valid (rotate_valid hf)))),
      readCoordinate_add (rotate_valid hf) (amplitude_smul (-1 : ℂ) (mate_valid (rotate_valid hf))),
      readCoordinate_smul (-1 : ℂ) (mate_valid (rotate_valid hf))]
  rw [hR]
  filter_upwards [Lp.coeFn_smul (-Complex.I/2 : ℂ) (v+(-1 : ℂ) • w),
    Lp.coeFn_add v ((-1 : ℂ) • w), Lp.coeFn_smul (-1 : ℂ) w,
    readCoordinate_rotate hf j, readCoordinate_mate (rotate_valid hf) j] with p h₁ h₂ h₃ h₄ h₅
  have hV : v p = _ := h₄
  have hW : w p = -(angularParity j : ℂ) * conj (v p) := h₅
  change ((-Complex.I/2 : ℂ) • (v+(-1 : ℂ) • w) : AreaRadialLp) p = _
  rw [h₁,Pi.smul_apply,h₂,Pi.add_apply,h₃,Pi.smul_apply,hW,hV]
  simp only [smul_eq_mul, partValue, ite_true]
  ring

/-- The measured inverse's actual white coordinates are the corresponding
cosine or sine transforms of its physical offset, in the unit angular axis. -/
theorem inverseScreen_white_offset_read (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (j : ModeIndex) (imag : Bool) :
    let v := inverseScreen c hY
    let f := frameRep (v : RealFrameAmbient)
    let hf := dialScreen_valid v
    let w := if imag then whiteImag f hf else whiteReal f hf
    (readCoordinate (frameRep_real w).1 j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p =>
      whiteSlotAxis j * ((whiteSlotSign imag j * radialScale c p.val *
        fourierSlot (whiteSlotOdd imag j) (markedOffset I Y j) p.val : ℝ) : ℂ) := by
  dsimp only
  let v := inverseScreen c hY
  let f := frameRep (v : RealFrameAmbient)
  have hf : Amplitude f := dialScreen_valid v
  have hV : dialScreenPoint f hf = v := Subtype.ext (dialScreen_rep v)
  have hF : (readCoordinate hf j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p =>
      (radialScale c p.val : ℂ) * transform1 (markedOffset I Y j) p.val := by
    unfold readCoordinate
    rw [hV]
    exact inverseScreen_offset_read c hY j
  have hRead : (readCoordinate (frameRep_real (if imag then whiteImag f hf else whiteReal f hf)).1 j :
      Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p =>
        partValue imag j (rotationFactor j * readCoordinate hf j p) := by
    cases imag
    · exact readCoordinate_whiteReal hf j
    · exact readCoordinate_whiteImag hf j
  filter_upwards [hRead,hF] with p hw hp
  rw [hw,hp]
  exact partValue_eq_slot imag j _ _

end QG.Scalar.Measurements.Area.Exterior
