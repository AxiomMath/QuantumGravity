import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWick
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeFitSymbol
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEnergyCutoffPrice

/-! The installed correction of Volume I (10.12), `sp:I:eq:physical-trace-correction`. -/

noncomputable section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private physicalTraceBandScreen physicalTraceBandScreen_high physicalTraceWhiteEntry from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWick
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : NormedAddCommGroup (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance : NormedSpace ℝ (screenSpace →L[ℝ] screenSpace) := inferInstance

variable {s : Schedule} {j : ℕ}

/-- The white contraction uses the same native label as the two cutoff terms. -/
def physicalTraceNativeCorrection {b : ℝ} (hb : 0 ≤ b) (χ : ℝ → ℝ)
    (F H : SignedFreeNativeEnergy b → ℝ) (z : SignedFreeNativeEnergy b) : ℝ :=
  χ (‖z‖ ^ 2) ^ 2 * H z +
    signedFreeNativeCutoffTerms hb χ F (ContinuousLinearMap.id ℝ _) z

private theorem physicalTraceNativeCorrection_contDiff {b : ℝ} (hb : 0 ≤ b) (χ : ℝ → ℝ)
    (F H : SignedFreeNativeEnergy b → ℝ)
    (hχ : ContDiff ℝ 4 χ) (hF : ContDiff ℝ 3 F) (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 2 (physicalTraceNativeCorrection hb χ F H) := by
  have hE : ContDiff ℝ 2 (fun z : SignedFreeNativeEnergy b => ‖z‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  have hχ₂ : ContDiff ℝ 2 χ := hχ.of_le (by decide)
  exact ((hχ₂.comp hE).pow 2 |>.mul hH).add
    (signedFreeNativeCutoffTerms_contDiff hb χ F _ hχ hF)

/-- The native correction extends the two physical Hessian contractions
together with the two energy-cutoff terms. The collar and the classical fit
are shared by all four terms. -/
theorem physicalTrace_nativeStage_correction (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (S₀ : Stage s j) (hBand : 2 ≤ s.band j)
      (A : Shear c) (B : WhiteBasis) {L : ℝ} (hL : 1 ≤ L) (strength t : ℝ)
      (F : Amp → ℝ)
      (β : NativeCollarEnergySpace (nativeRadialScalarStage S₀) → ℝ)
      (_hβ : ContDiff ℝ 4 β) (K : ℕ → ℝ)
      (_hK : ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ K m)
      (_hInactive : ∀ p, nativeCollarPower (nativeRadialScalarStage S₀) p ≤ S₀.edge → β p = 0)
      {ι : Type} [Fintype ι]
      (_basis : OrthonormalBasis ι ℝ (NativeCollarEnergySpace (nativeRadialScalarStage S₀)))
      (χ : ℝ → ℝ) (_hχ : ContDiff ℝ 4 χ),
      let S := nativeRadialScalarStage S₀
      let b := s.band j
      let E := SignedFreeNativeEnergy b
      let hb : 0 ≤ b := (show (0 : ℝ) ≤ 2 by norm_num).trans hBand
      let price := signedFreeNativeTracePrice C b L strength t
      let fitted : E → ℝ := physicalTraceNativeFitSymbol S₀ β
      let literal (w : screenSpace) := ∫ y : Space3,
        (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
          regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
            (S.project (DS.translate y (frameRep w)))
      ∃ (U : E →L[ℝ] screenSpace →L[ℝ] screenSpace)
        (D : ((Fin S.count × Bool) × (Fin S.count × Bool)) →
          PhysicalTraceIndex ι → PhysicalTraceSummand (volume : Measure Space3) E screenSpace)
        (G : E → ℝ),
        let T (z : E) := (1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z
        let J := physicalTraceNativeCorrection hb χ fitted (T + G)
        ‖U‖ ≤ 2 * Real.sqrt price ∧ ContDiff ℝ 2 J ∧
        (∀ z, ‖T z‖ ≤ (1/2 : ℝ) * ∑ i, ∑ k, (D i k).valuePrice U z ∧
          ‖fderiv ℝ T z‖ ≤ (1/2 : ℝ) * ∑ i, ∑ k, (D i k).slopePrice U z ∧
          ‖iteratedFDeriv ℝ 2 T z‖ ≤ (1/2 : ℝ) * ∑ i, ∑ k, (D i k).secondPriceBound U z) ∧
        (∀ z, ‖G z‖ ≤ price * ‖z‖^2 ∧ ‖fderiv ℝ G z‖ ≤ 2 * price * ‖z‖ ∧
          ‖iteratedFDeriv ℝ 2 G z‖ ≤ 2 * price) ∧
        (∀ x : SignedFreeNativeBand b, U ((signedFreeNativeEnergyRead b).rangeRestrict x) =
          t • physicalWickShear
            (signedFreeNativeWickForm A (zero_lt_one.trans_le hL) strength (frameRep x))) ∧
        ∀ x : SignedFreeNativeBand b,
          (∀ y ∈ closedBall (0 : Space3) b,
            β =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y (frameRep x)))]
              nativeCollarLiteralQuotient S F) →
          (∀ y ∉ closedBall (0 : Space3) b,
            probePower S.probe (S.project (DS.translate y (frameRep x))) ≤ S.edge / 2) →
          let z := (signedFreeNativeEnergyRead b).rangeRestrict x
          let w := physicalTraceBandScreen x
          let entry (a : ℕ × Bool) := physicalTraceWhiteEntry literal w (U z)
            (normalTraceWhiteBasis B a)
          let fittedLiteral (v : E) :=
            regularNativeEnergySymbol S.probe (regularEnergyNativeFree S)
              (regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)) S.project
              (signedFreeNativeEnergyRep v)
          let cut := signedFreeNativeCutoffTerms hb χ fittedLiteral (ContinuousLinearMap.id ℝ _) z
          HasSum (fun i => χ (‖z‖ ^ 2) ^ 2 * ((entry (i, false) + entry (i, true)) +
            normalTracePairDiagonal (U z) (nativeWeight_measurable S) (Real.sqrt_nonneg _)
              (nativeWeight_bound S) B i)) (J z - cut) := by
  obtain ⟨C, hC, hWick⟩ := physicalTrace_nativeStage_wick (s := s) (j := j) c
  refine ⟨C, hC, ?_⟩
  intro S₀ hBand A B L hL strength t F β hβ K hK hInactive ι _ basis χ hχ S b E hb price fitted literal
  obtain ⟨U, D, G, hU, hT, hG, hTprice, hGprice, hRead, hTrace⟩ :=
    hWick S₀ hBand A B hL strength t F β hβ K hK hInactive basis
  have hK₃ (m : ℕ) (hm : m ≤ 3) (p : NativeCollarEnergySpace S) :
      ‖iteratedFDeriv ℝ m β p‖ ≤ K m :=
    hK m (hm.trans (by decide)) p
  have hFitted : ContDiff ℝ 3 fitted :=
    (physicalTraceNativeFitSymbol_jets S₀ β (hβ.of_le (by decide)) K hK₃).1
  refine ⟨U, D, G, hU, physicalTraceNativeCorrection_contDiff hb χ fitted _ hχ hFitted
    (hT.add hG), hTprice, hGprice, hRead, ?_⟩
  intro x hIn hExt z w entry fittedLiteral cut
  have hRep : signedFreeNativeEnergyRep z =ᵐ[volume] frameRep x :=
    signedFreeNativeEnergyRep_read x
  have hBandRead : signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand b (frameRep x) :=
    hRep.trans (physicalTraceBandScreen_high x)
  have hFit : fitted =ᶠ[𝓝 z] fittedLiteral :=
    physicalTraceNativeFitSymbol_germ S₀ β F z (frameRep x) hBand hBandRead hInactive hIn hExt
  have hCut : cut =
      signedFreeNativeCutoffTerms hb χ fitted (ContinuousLinearMap.id ℝ _) z := by
    unfold cut signedFreeNativeCutoffTerms
    change _ * fittedLiteral z * _ + _ * fderiv ℝ fittedLiteral z _ =
      _ * fitted z * _ + _ * fderiv ℝ fitted z _
    rw [hFit.eq_of_nhds, hFit.fderiv_eq]
  have h := (hTrace x hIn hExt).mul_left (χ (‖z‖ ^ 2) ^ 2)
  change HasSum _ (physicalTraceNativeCorrection hb χ fitted _ z - cut)
  rw [hCut, physicalTraceNativeCorrection, add_sub_cancel_right]
  exact h

end QG.Scalar.Fields
