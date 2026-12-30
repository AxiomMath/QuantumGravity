import QG.Scalar.Measurements.Area.Exterior.Screen
import QG.Scalar.Measurements.Area.Modular.AreaCommutantIntegral

/-! Turn the exact white pairings into original exterior Weyl labels. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Measurements.Area.Synthesis QG.Scalar.Evaporation.TerminalPhysicalReflection
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private inverseScreen inverseScreen_rep from QG.Scalar.Measurements.Area.Synthesis.Projection
open private readCoordinate readCoordinate_mate angularParity_values
  from QG.Scalar.Measurements.Area.Exterior.White
open private dialScreenPoint dialScreen_rep dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector

private theorem whiteSlotAxis_mate (j : ModeIndex) (r : ℝ) :
    -(angularParity j : ℂ) * conj (whiteSlotAxis j * (r : ℂ)) = whiteSlotAxis j * (r : ℂ) := by
  rcases angularParity_values j with hj | hj <;>
    norm_num [whiteSlotAxis, hj]

private theorem screen_realSection_of_axis (u : dialScreen) (r : ModeIndex → Ioi (0 : ℝ) → ℝ)
    (hu : ∀ j, (areaEnclosureScreenCoordinates 0 u j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => whiteSlotAxis j * (r j p : ℂ)) : RealSection (frameRep (u : RealFrameAmbient)) := by
  let f := frameRep (u : RealFrameAmbient)
  have hf : Amplitude f := dialScreen_valid u
  have hU : dialScreenPoint f hf = u := Subtype.ext (dialScreen_rep u)
  have hm : dialScreenPoint (realMate f) (mate_valid hf) = u := by
    apply (areaEnclosureScreenCoordinates 0).injective
    apply lp.ext
    funext j
    apply Lp.ext
    have h := readCoordinate_mate hf j
    unfold readCoordinate at h
    rw [hU] at h
    filter_upwards [h, hu j] with p hp hq
    rw [hp, hq, whiteSlotAxis_mate]
  have hm' : ampLp (realMate f) = (u : RealFrameAmbient) := congrArg Subtype.val hm
  refine ⟨hf,?_⟩
  have hRep := frameRep_ampLp (mate_valid hf)
  rw [hm'] at hRep
  exact hRep.symm

/-- The first exterior label tests the imaginary white slot. The second
is `i/2` times its corrected real white amplitude. -/
def exteriorWhiteAmplitude (imag : Bool) (u : dialScreen) : Amp :=
  (if imag then (1 : ℂ) else Complex.I/2) • undoScalar (frameRep (u : RealFrameAmbient))

private theorem exteriorWhiteAmplitude_valid (imag : Bool) (u : dialScreen) :
    Amplitude (exteriorWhiteAmplitude imag u) := amplitude_smul _ (undo_valid (dialScreen_valid u))

private theorem exteriorWhiteAmplitude_pair (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (imag : Bool) (u : dialScreen)
    (hu : RealSection (frameRep (u : RealFrameAmbient)))
    (h : ⟪u, measuredWhiteScreen c hY imag⟫_ℂ = 0) :
    (pairAmp (exteriorWhiteAmplitude imag u) ((markedModeInverse c I).inverse (transformShape Y))).im = 0 := by
  let a := frameRep (u : RealFrameAmbient)
  let b := frameRep (inverseScreen c hY : RealFrameAmbient)
  have hb : Amplitude b := dialScreen_valid _
  let x := whiteReal b hb
  let y := whiteImag b hb
  let P (z : realFrameSpace) := pairAmp (undoScalar a) (configuration z)
  have hPeq (z : realFrameSpace) : P z = pairAmp a (frameRep z) := undo_pair a (frameRep z)
  have hP (z : realFrameSpace) : ((P z).re : ℂ) = P z := by
    rw [hPeq]
    exact realSection_pair_real hu (frameRep_real z)
  have hz : P (if imag then y else x) = 0 := by
    rw [hPeq]
    rw [← ampLp_inner hu.1 (frameRep_real _).1, dialScreen_rep u]
    exact h
  have hD := whiteCoordinates_decompose hb
  have hB : b = (markedModeInverse c I).inverse (transformShape Y) := inverseScreen_rep c hY
  rw [← hB, realFrame_pair_congr EventuallyEq.rfl hD]
  unfold exteriorWhiteAmplitude
  rw [pair_smul_left, pair_add_right (config_valid x)
    (amplitude_smul _ (config_valid y)) (undo_valid hu.1), pair_smul_right]
  change (conj (if imag then (1 : ℂ) else Complex.I/2) * (P x+Complex.I*P y)).im = 0
  cases imag
  · change P x = 0 at hz
    rw [hz, ← hP y]
    norm_num [Complex.div_im, Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  · change P y = 0 at hz
    rw [hz, ← hP x]
    simp

/-- The finitely supported corrected white label gives an original Weyl
in the commutant, simultaneously for every chosen measured profile. -/
theorem exists_correctedExterior_whiteWeyl {c : Constants} {X : Realized c}
    {e : QG.Canonical.Background X} {I : Band} {H : Harmonics} (w : Field X) (F : FlatInverse e H I)
    (hF : F.inverse = (markedModeInverse c I).inverse) (S : Set Species) {L : ℝ} (hL : 0 < L)
    (imag : Bool) (M : ℕ) {R B : ℝ} (hR : 0 ≤ R) (hRI : 2*I.B+|2*I.center| ≤ R)
    (q : ModeIndex → ℝ → ℝ) (hq : ∀ j, Measurable (q j))
    (hqL : ∀ j, MemLp (q j) 2 (volume.restrict (Ioi 0)))
    (hqS : ∀ j p, p ∈ Ioi 0 → B < p → q j p = 0) (hqF : (Function.support q).Finite) :
    ∃ u : dialScreen, (∀ j,
      (areaEnclosureScreenCoordinates 0 u j : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p =>
        whiteSlotAxis j * (correctedPacket R (whiteSlotOdd imag j) (exteriorCorrectionOrder M j) (q j) p.val : ℂ)) ∧
      unitaryOp (w.W (dilate L (exteriorWhiteAmplitude imag u))) ∈ commutant (intervalAlgebra w F S L) := by
  obtain ⟨u,hu,hP⟩ := exists_correctedScreen c I imag M hR hRI q hq hqL hqS hqF
  have hU := screen_realSection_of_axis u
    (fun j p => correctedPacket R (whiteSlotOdd imag j) (exteriorCorrectionOrder M j) (q j) p.val) hu
  refine ⟨u,hu,areaExteriorWeyl_mem_commutant w F S hL (exteriorWhiteAmplitude_valid imag u) ?_⟩
  intro Y _ hY
  rw [QG.Canonical.Null.FlatInverse.test, hF]
  exact exteriorWhiteAmplitude_pair c hY imag u hU (hP Y hY)

end QG.Scalar.Measurements.Area.Exterior
