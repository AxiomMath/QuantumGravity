import QG.Scalar.Measurements.Area.Exterior.White
import QG.Scalar.Measurements.Area.Exterior.Mask

/-! Assemble the corrected radial pairs on the complete measured screen. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Scalar.Barriers QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Measurements.Area.Synthesis
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private readCoordinate whiteSlotSign from QG.Scalar.Measurements.Area.Exterior.White
open private inverseScreen from QG.Scalar.Measurements.Area.Synthesis.Projection
open private dialScreenPoint dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private radialScale from QG.Scalar.Measurements.Area.Traces.Modes
open private bounded_radial_integrable radialBudget_integrable from QG.Scalar.Measurements.Area.Exterior.Mask

/-- The infrared correction uses a fixed order on every angular mode.
Only the unrestricted scalar modes need a positive subtraction order. -/
def exteriorCorrectionOrder (M : ℕ) (j : ModeIndex) : ℕ :=
  if j.type = .scalar ∧ M < j.degree then M+1 else 0

/-- The actual white screen of the marked inverse in the selected real slot. -/
def measuredWhiteScreen (c : Constants) {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    (imag : Bool) : dialScreen :=
  let v := inverseScreen c hY
  let f := frameRep (v : RealFrameAmbient)
  let hf := dialScreen_valid v
  let w := if imag then whiteImag f hf else whiteReal f hf
  dialScreenPoint (frameRep w) (frameRep_real w).1

private theorem radialScale_sqrt (c : Constants) {p : ℝ} (hp : 0 < p) :
    radialScale c p = (4/Real.sqrt (2*c.hbar))*Real.sqrt p := by
  unfold radialScale
  rw [Real.sqrt_mul (by positivity [c.quantum])]
  have hA : Real.sqrt (2*c.hbar) ≠ 0 := by positivity [c.quantum]
  have hB : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  field_simp [hA,hB]
  exact (Real.sq_sqrt hp.le).symm

private theorem mode_correctedPair_zero (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (imag : Bool) (M : ℕ) (j : ModeIndex)
    {R B : ℝ} (hR : 0 ≤ R) (hRI : 2*I.B+|2*I.center| ≤ R) {q : ℝ → ℝ}
    (hq : Measurable q) (hqL : MemLp q 2 (volume.restrict (Ioi 0)))
    (hqS : ∀ p ∈ Ioi 0, B < p → q p = 0) :
    let d := correctedPacket R (whiteSlotOdd imag j) (exteriorCorrectionOrder M j) q
    let A := whiteSlotAxis j
    let f := areaEnclosureScreenCoordinates 0 (measuredWhiteScreen c hY imag) j
    (∫ p : Ioi (0 : ℝ), conj (A * (d p.val : ℂ)) * f p ∂areaRadialMeasure) = 0 := by
  dsimp only
  let n := exteriorCorrectionOrder M j
  let g := markedOffset I Y j
  let odd := whiteSlotOdd imag j
  let d := correctedPacket R odd n q
  obtain ⟨hgI,hgL,hgS,hgM,hgZ⟩ := markedOffset_data I hY j
  have hGS (x : ℝ) (hx : x ∉ Icc (-R) R) : g x = 0 := by
    apply hgS x
    exact fun h => hx ⟨(neg_le_neg hRI).trans h.1,h.2.trans hRI⟩
  have hGZ (k : ℕ) (hk : k < n) : (∫ x : ℝ, x^k*g x) = 0 := by
    by_cases hj : j.type = .scalar ∧ M < j.degree
    · have hk' : k < M+1 := by simpa [n, exteriorCorrectionOrder, hj] using hk
      exact hgZ k ((Nat.le_of_lt_succ hk').trans_lt hj.2) hj.1
    · simp [n, exteriorCorrectionOrder, hj] at hk
  have hQ (k : ℕ) : IntegrableOn (fun p : ℝ => p^k*(Real.sqrt p*q p)) (Ioi 0) := by
    have hW : Continuous (fun p : ℝ => p^k*Real.sqrt p) := by fun_prop
    simpa only [mul_assoc] using bounded_radial_integrable hqL hqS hW
  have hExact := correctedPacket_exact R hR odd n hq (bounded_radial_integrable hqL hqS Real.continuous_sqrt)
    (fun k _ => hQ k) (radialBudget_integrable R n hqL hqS) hgI hgL hGS (fun k _ => hgM k) hGZ
  let C := whiteSlotSign imag j * (4/Real.sqrt (2*c.hbar))
  let F (p : ℝ) := d p * (Real.sqrt p * fourierSlot odd g p)
  have hRead := inverseScreen_white_offset_read c hY j imag
  have hForm : (fun p : Ioi (0 : ℝ) => conj (whiteSlotAxis j * (d p.val : ℂ)) *
      areaEnclosureScreenCoordinates 0 (measuredWhiteScreen c hY imag) j p) =ᵐ[areaRadialMeasure]
      (fun p => (C : ℂ)*(F p.val : ℂ)) := by
    filter_upwards [hRead] with p hp
    unfold measuredWhiteScreen
    unfold readCoordinate at hp
    rw [hp, radialScale_sqrt c p.property]
    unfold F C odd g
    by_cases hj : QG.Scalar.Evaporation.TerminalPhysicalReflection.angularParity j = 1 <;>
      simp only [whiteSlotAxis, hj, ite_true, ite_false, map_mul, map_neg, Complex.conj_I, neg_neg,
        Complex.conj_ofReal, one_mul, Complex.ofReal_mul]
    case pos =>
      ring_nf
      simp [Complex.I_sq]
    case neg => ring
  change (∫ p : Ioi (0 : ℝ), conj (whiteSlotAxis j*(d p.val : ℂ)) * _ ∂areaRadialMeasure) = _
  rw [integral_congr_ae hForm, integral_const_mul, integral_subtype_comap measurableSet_Ioi (fun p => (F p : ℂ))]
  have hInt : (∫ p in Ioi (0 : ℝ), (F p : ℂ)) = ((∫ p in Ioi (0 : ℝ), F p : ℝ) : ℂ) := integral_ofReal
  rw [hInt]
  change (C : ℂ) * ((∫ p in Ioi (0 : ℝ), F p : ℝ) : ℂ) = 0
  rw [hExact, Complex.ofReal_zero, mul_zero]

/-- A screened label with the corrected rows is orthogonal to the selected
real white coordinate of every smooth measured profile on the marked band. -/
theorem correctedScreen_white_inner_zero (c : Constants) (I : Band) (imag : Bool) (M : ℕ)
    {R B : ℝ} (hR : 0 ≤ R) (hRI : 2*I.B+|2*I.center| ≤ R) (q : ModeIndex → ℝ → ℝ)
    (hq : ∀ j, Measurable (q j)) (hqL : ∀ j, MemLp (q j) 2 (volume.restrict (Ioi 0)))
    (hqS : ∀ j p, p ∈ Ioi 0 → B < p → q j p = 0) (u : dialScreen)
    (hu : ∀ j, (areaEnclosureScreenCoordinates 0 u j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => whiteSlotAxis j * (correctedPacket R (whiteSlotOdd imag j)
        (exteriorCorrectionOrder M j) (q j) p.val : ℂ))
    {Y : Profile} (hY : smoothList Y I.range) :
    ⟪u, measuredWhiteScreen c hY imag⟫_ℂ = 0 := by
  rw [← (areaEnclosureScreenCoordinates 0).inner_map_map, lp.inner_eq_tsum]
  have hMode (j : ModeIndex) :
      ⟪areaEnclosureScreenCoordinates 0 u j, areaEnclosureScreenCoordinates 0 (measuredWhiteScreen c hY imag) j⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (mode_correctedPair_zero c hY imag M j hR hRI (hq j) (hqL j) (hqS j))
    filter_upwards [hu j] with p hp
    simp only [RCLike.inner_apply]
    rw [hp]
    exact mul_comm _ _
  simp [hMode]

end QG.Scalar.Measurements.Area.Exterior
