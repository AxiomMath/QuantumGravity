import QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionInstalledPrices

/-! The priced symbol uses the literal fitted germ in both scalar cutoff terms. -/

noncomputable section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Integration
open private physicalTraceBandScreen physicalTraceBandScreen_high physicalTraceWhiteEntry from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWick
open private nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

/-- The original paired white summand, with the translated fitted Hessian
and the free normal contraction on the same native band and shear. -/
def registeredCorrectionWhitePair (V : Stage s j) (F : Amp → ℝ)
    (U : SignedFreeNativeEnergy (s.band j) →L[ℝ] screenSpace →L[ℝ] screenSpace)
    (white : WhiteBasis) (x : SignedFreeNativeBand (s.band j)) (i : ℕ) : ℝ :=
  let S := nativeRadialScalarStage V
  let literal (w : screenSpace) := ∫ y : Space3,
    (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
      regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
        (S.project (DS.translate y (frameRep w)))
  let z := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict x
  let entry (a : ℕ × Bool) := physicalTraceWhiteEntry literal (physicalTraceBandScreen x) (U z)
    (normalTraceWhiteBasis white a)
  (entry (i, false) + entry (i, true)) +
    normalTracePairDiagonal (U z) (nativeWeight_measurable S) (Real.sqrt_nonneg _)
      (nativeWeight_bound S) white i

/-- The two energy-cutoff terms evaluated with the literal fitted quotient. -/
def registeredCorrectionLiteralCut (V : Stage s j) (F : Amp → ℝ)
    (x : SignedFreeNativeBand (s.band j)) : ℝ :=
  let S := nativeRadialScalarStage V
  let fitted (v : SignedFreeNativeEnergy (s.band j)) :=
    regularNativeEnergySymbol S.probe (regularEnergyNativeFree S)
      (regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S))
      S.project (signedFreeNativeEnergyRep v)
  signedFreeNativeCutoffTerms ((s.slow s.band (by simp)).2.2 j).le
    (fun e => s.χ j (r j * e)) fitted (ContinuousLinearMap.id ℝ _)
    ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict x)

/-- Add the two literal fitted-germ terms to the paired white series at an
admitted native signed high-band input. The derivative is in the signed
native energy norm and the representative uses Fourier Lebesgue measure. -/
theorem physicalTrace_registeredCorrection_literal_hasSum {s : Schedule} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (V : RegisteredFractionInstallation a s)
    {F : ℕ → Amp → ℝ} {order : ℕ} (B : NativeCollarInstallationThrough order a V F)
    (j : ℕ) (hBand : 2 ≤ s.band j) (x : SignedFreeNativeBand (s.band j))
    (H : SignedFreeNativeEnergy (s.band j) → ℝ) (white : ℕ → ℝ)
    (hWhite : HasSum white (H ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict x)))
    (hIn : ∀ y ∈ closedBall (0 : Space3) (s.band j),
      B.extension j =ᶠ[𝓝 (nativeCollarProjectedLabel (V.stage j) (DS.translate y (frameRep x)))]
        nativeCollarLiteralQuotient (V.stage j) (F j))
    (hExt : ∀ y ∉ closedBall (0 : Space3) (s.band j),
      probePower (V.stage j).probe ((V.stage j).project (DS.translate y (frameRep x))) ≤ (V.stage j).edge / 2) :
    let b := s.band j
    let χ e := s.χ j (r j * e)
    let z := (signedFreeNativeEnergyRead b).rangeRestrict x
    let S := nativeRadialScalarStage (V.stage j)
    let hb := ((s.slow s.band (by simp)).2.2 j).le
    let fitted := physicalTraceNativeFitSymbol (V.stage j) (registeredCorrectionCollar V B j)
    let fittedLiteral (v : SignedFreeNativeEnergy b) :=
      regularNativeEnergySymbol S.probe (regularEnergyNativeFree S)
        (regularEnergyLocalQuotient S.probe S.cutoff (F j) (regularEnergyNativeFree S)) S.project
        (signedFreeNativeEnergyRep v)
    let cut := signedFreeNativeCutoffTerms hb χ fittedLiteral (ContinuousLinearMap.id ℝ _) z
    HasSum (fun i => χ (‖z‖ ^ 2) ^ 2 * white i) (physicalTraceNativeCorrection hb χ fitted H z - cut) := by
  intro b χ z S hb fitted fittedLiteral cut
  have hRep : signedFreeNativeEnergyRep z =ᵐ[volume] frameRep x :=
    signedFreeNativeEnergyRep_read x
  have hRep' : signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand b (frameRep x) :=
    hRep.trans (physicalTraceBandScreen_high x)
  have hFit : fitted =ᶠ[𝓝 z] fittedLiteral := by
    refine physicalTraceNativeFitSymbol_germ (V.stage j) _ (F j) z (frameRep x) hBand hRep'
      (registeredCorrectionCollar_inactive V B j)
      (fun y hy => registeredCorrectionCollar_germ V B j _ (hIn y hy)) (fun y hy => ?_)
    change probePower (V.stage j).probe (S.project _) ≤ (V.stage j).edge / 2
    rw [nativeRadialScalarStage_project, ← V.project]
    exact hExt y hy
  have hCut : cut = signedFreeNativeCutoffTerms hb χ fitted (ContinuousLinearMap.id ℝ _) z := by
    unfold cut signedFreeNativeCutoffTerms
    change _ * fittedLiteral z * _ + _ * fderiv ℝ fittedLiteral z _ =
      _ * fitted z * _ + _ * fderiv ℝ fitted z _
    rw [hFit.eq_of_nhds, hFit.fderiv_eq]
  rw [hCut, physicalTraceNativeCorrection, add_sub_cancel_right]
  exact hWhite.mul_left (χ (‖z‖ ^ 2) ^ 2)

end QG.Scalar.Geometry
