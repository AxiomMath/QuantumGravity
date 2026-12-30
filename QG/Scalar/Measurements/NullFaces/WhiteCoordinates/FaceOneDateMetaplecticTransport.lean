import QG.Boson.Vacuum
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateMetaplecticFrame
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFrameCoordinates
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPayload

/-! The ordered quadratic lift ending at the already corrected frame. -/

noncomputable section

open Set Matrix MeasureTheory
open scoped Classical InnerProductSpace Matrix.Norms.L2Operator NNReal
open QG.ScalarModel QG.Boson QG.Recognition
open QG.Canonical.CompactModes (numberGraph)

namespace QG.Scalar.Laboratory

open QG.Scalar.Evaporation.TerminalSymplecticPath
open QG.Scalar.Evaporation.TerminalQuadraticGraph
open QG.Scalar.Evaporation.TerminalQuadraticCompactTransport
open QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates
open QG.Scalar.Evaporation.TerminalQuadraticBlockRates
open QG.Scalar.Geometry.PriorGaussian
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private generator_le_of_bounds from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAmbientFlow
open private near_of_log from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticCompactTransport
open private physicalWeyl_congr from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

/-- Use the established finite-mode metaplectic transport with both
endpoints fixed by their literal physical quadratures. -/
theorem faceOneDate_sameForm_transport {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (J₀ : (E →L[ℝ] E)ˣ) (A Δ : E →L[ℝ] QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n)
    (hStart : frameForm (↑(positionMomentumUnit n)) A = J₀)
    (hEnd : frameForm (↑(positionMomentumUnit n)) (A + Δ) = J₀)
    (hDefect : ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ *
      (‖(↑(positionMomentumUnit n) : QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n →L[ℝ] QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n)‖ * (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖) ≤ 1 / 2) :
    ∃ T : CompactTransport (positionMomentumUnit n) J₀ A Δ, T.correctedFrame = A + Δ := by
  let J := positionMomentumUnit n
  have hJ : (↑J : QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n →L[ℝ] QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n) = phaseMap n positionMomentumJ := rfl
  have hSkew : (↑J : QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n →L[ℝ] QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n).adjoint = -↑J := by
    rw [hJ, ← show star (phaseMap n positionMomentumJ) =
      (phaseMap n positionMomentumJ).adjoint from rfl, ← map_star]
    rw [show star (positionMomentumJ : PhaseMatrix n) = positionMomentumJᵀ from
      Matrix.conjTranspose_eq_transpose_of_trivial _, positionMomentumJ_transpose, map_neg]
  obtain ⟨D, L, V, hD, hL, hVc, hData⟩ :=
    faceOneDate_sameForm_interpolation (↑J : QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n →L[ℝ] QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase n) hSkew
      A Δ J₀ hStart hEnd hDefect
  have hBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤
        transportMajorant J J₀ A Δ :=
    generator_le_of_bounds J J₀ (L t) (V t) (hData t ht).2.2.2.1 (hData t ht).2.2.2.2
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : frameForm ↑J (L t) = J₀ :=
    (hData t ht).2.2.1
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt L (V t) t :=
    (hData t ht).2.1
  obtain ⟨P⟩ := exists_classicalPath J hJ J₀ L V (transportMajorant J J₀ A Δ) hF hV hVc hBound
  let T : CompactTransport J J₀ A Δ :=
    ⟨D, L, V, hL, fun t ht => (hData t ht).1, hF, hV, hVc, hBound, P⟩
  exact ⟨T, by simp only [CompactTransport.correctedFrame, T, hD,
    ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]⟩

/-- The endpoint transports the actual ordinary Weyls and has both
discrepancy bounds on the original Fock space. The finite chart uses no
additional assumption on spectator vectors. -/
theorem faceOneDate_metaplectic_of_chart {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : ι → Amp} (C : PhaseChart g) {c : Constants} (x : Realized c)
    (J₀ : (E →L[ℝ] E)ˣ) (A Δ : E →L[ℝ] QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase C.n)
    (hStart : frameForm (↑(positionMomentumUnit C.n)) A = J₀)
    (hEnd : frameForm (↑(positionMomentumUnit C.n)) (A + Δ) = J₀)
    (hDefect : ‖(↑J₀⁻¹ : E →L[ℝ] E)‖ *
      (‖(↑(positionMomentumUnit C.n) : QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase C.n →L[ℝ] QG.Scalar.Evaporation.TerminalQuadraticGraph.Phase C.n)‖ *
        (2 * ‖A‖ + ‖Δ‖) * ‖Δ‖) ≤ 1 / 2)
    (hSmall : (transportMajorant (positionMomentumUnit C.n) J₀ A Δ : ℝ) ≤ Real.log (3 / 2))
    {δ : ℝ} (hRate : blockRate C.n (transportMajorant (positionMomentumUnit C.n) J₀ A Δ) ≤ δ) :
    ∃ V₀ : Unitary x.H x.H,
      (∀ (a : E) (f k : Amp), Amplitude f → Amplitude k →
        ampLp f = ampLp (C.amplitudeAt (A a)) → ampLp k = ampLp (C.amplitudeAt ((A + Δ) a)) →
        ∀ v, V₀ (x.F.D f v) = x.F.D k (V₀ v)) ∧
      ‖V₀.symm (originalSectors x).vac - (originalSectors x).vac‖ ≤ δ ∧
      ∀ v G, numberGraph x v G →
        ‖V₀ v - v‖ ≤ δ * G ∧ ‖V₀.symm v - v‖ ≤ δ * G := by
  obtain ⟨T, hT⟩ := faceOneDate_sameForm_transport J₀ A Δ hStart hEnd hDefect
  let V₀ := T.endpoint x C.modes C.valid C.gram hSmall
  have hGraph : ∀ v G, numberGraph x v G →
      ‖V₀ v - v‖ ≤ δ * G ∧ ‖V₀.symm v - v‖ ≤ δ * G :=
    fun v G hv => T.endpoint_graph x C.modes C.valid C.gram hSmall hRate v G hv
  have hVac : numberGraph x (originalSectors x).vac 1 := by
    let S := originalSectors x
    have heq : S.vac = x.F.o := by
      apply S.ext
      intro m
      exact (S.exponential zero_amplitude m).trans (x.F.exponential 0 zero_amplitude m).symm
    have hWave (m : ℕ) (hm : m ≠ 0) :
        x.F.wave m S.vac =ᵐ[MeasureTheory.volume] 0 := by
      rw [heq]
      exact vacuum_positive x.F hm
    have hn := whiteWickNumberGraph_of_count x 0 S.vac hWave
    simpa only [Nat.cast_zero, add_zero, one_pow, Real.sqrt_one, one_mul, S.vac_norm] using hn
  refine ⟨V₀, fun a f k hf hk hfa hka v => ?_, ?_, hGraph⟩
  · rw [physicalWeyl_congr x.F hf (C.amplitudeAt_valid _) hfa,
      physicalWeyl_congr x.F hk (C.amplitudeAt_valid _) hka]
    change V₀ (x.F.D (finiteLabel C.modes (oscillatorLabel ((A a).ofLp))) v) =
      x.F.D (finiteLabel C.modes (oscillatorLabel (((A + Δ) a).ofLp))) (V₀ v)
    rw [← hT]
    exact T.endpoint_weyl x C.modes C.valid C.gram hSmall a v
  · simpa only [mul_one] using (hGraph _ 1 hVac).2

end QG.Scalar.Laboratory
