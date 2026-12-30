import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeStage
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyRep
import QG.Scalar.Fields.Energy.Traces.PhysicalTracePairedWhite
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInstalledFreeCorrection

/-! Both fitted Hessian terms contracted against one installed Wick covariance. -/

noncomputable section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : NormedAddCommGroup (screenSpace →L[ℝ] screenSpace) := inferInstance
local instance : NormedSpace ℝ (screenSpace →L[ℝ] screenSpace) := inferInstance

variable {s : Schedule} {j : ℕ}

private def physicalTraceBandScreen {b : ℝ} (x : SignedFreeNativeBand b) : screenSpace :=
  ⟨x, x.2.1⟩

private theorem physicalTraceBandScreen_high {b : ℝ} (x : SignedFreeNativeBand b) :
    frameRep (physicalTraceBandScreen x) =ᵐ[volume] registeredTrace_highBand b (frameRep x) := by
  have h : ∀ᵐ k ∂volume, ‖k‖ ∉ Iic (b^2) → frameRep x k = 0 := x.2.2
  filter_upwards [h] with k hk
  change frameRep x k = {p : Space3 | ‖p‖ ≤ b^2}.indicator (frameRep x) k
  by_cases hK : k ∈ {p : Space3 | ‖p‖ ≤ b^2}
  · rw [indicator_of_mem hK]
  · rw [indicator_of_notMem hK, hk hK]

private def physicalTraceWhiteEntry (F : screenSpace → ℝ) (w : screenSpace)
    (U : screenSpace →L[ℝ] screenSpace) (v : screenSpace) : ℝ :=
  (1/8 : ℝ) * (fderiv ℝ (fderiv ℝ F) w v (U v) +
    fderiv ℝ (fderiv ℝ F) w (U v) v + fderiv ℝ (fderiv ℝ F) w (U v) (U v))

/-- The physical translated quotient and the tapered free energy use one
screened Wick shear and one white basis. Their combined half-contraction has
an energy-chart extension on the full high band. -/
theorem physicalTrace_nativeStage_wick (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (S₀ : Stage s j) (_hBand : 2 ≤ s.band j)
      (A : Shear c) (B : WhiteBasis) {L : ℝ} (hL : 1 ≤ L) (strength t : ℝ)
      (F : Amp → ℝ)
      (β : NativeCollarEnergySpace (nativeRadialScalarStage S₀) → ℝ)
      (_hβ : ContDiff ℝ 4 β) (K : ℕ → ℝ)
      (_hK : ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ K m)
      (_hInactive : ∀ p, nativeCollarPower (nativeRadialScalarStage S₀) p ≤ S₀.edge → β p = 0)
      {ι : Type} [Fintype ι]
      (_basis : OrthonormalBasis ι ℝ (NativeCollarEnergySpace (nativeRadialScalarStage S₀))),
      let S := nativeRadialScalarStage S₀
      let b := s.band j
      let E := SignedFreeNativeEnergy b
      let price := signedFreeNativeTracePrice C b L strength t
      let literal (w : screenSpace) := ∫ y : Space3,
        (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
          regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
            (S.project (DS.translate y (frameRep w)))
      ∃ (U : E →L[ℝ] screenSpace →L[ℝ] screenSpace)
        (D : ((Fin S.count × Bool) × (Fin S.count × Bool)) →
          PhysicalTraceIndex ι → PhysicalTraceSummand (volume : Measure Space3) E screenSpace)
        (G : E → ℝ),
        let T (z : E) := (1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z
        ‖U‖ ≤ 2 * Real.sqrt price ∧ ContDiff ℝ 2 T ∧ ContDiff ℝ 2 G ∧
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
          HasSum (fun i => (entry (i, false) + entry (i, true)) +
            normalTracePairDiagonal (U z) (nativeWeight_measurable S) (Real.sqrt_nonneg _)
              (nativeWeight_bound S) B i) (T z + G z) := by
  obtain ⟨C₁, hC₁, hShear⟩ := signedFreeNativeShear_exists c
  obtain ⟨C₂, hC₂, hFree⟩ := physicalWickShear_native_energyExtension (s := s) (j := j) c
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun S₀ hBand A B L hL strength t F β hβ K hK hInactive ι _ basis => ?_⟩
  let S := nativeRadialScalarStage S₀
  let b := s.band j
  let E := SignedFreeNativeEnergy b
  let I := ContinuousLinearMap.id ℝ E
  let white := physicalTracePairedWhite B
  have hWhite (n : ℕ) : white n = normalTraceWhiteBasis B (physicalTraceWhiteIndex n) :=
    physicalTracePairedWhite_apply B n
  have hb : 1 ≤ b := by dsimp only [b]; linarith
  have hbb : s.band j ≤ b^2 := by change b ≤ b^2; nlinarith only [mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hb)]
  have hPrice {u v : ℝ} (h : u ≤ v) : signedFreeNativeTracePrice u b L strength t ≤
      signedFreeNativeTracePrice v b L strength t := by
    unfold signedFreeNativeTracePrice
    gcongr
  obtain ⟨U, hU, hUread⟩ := hShear A B hb hL strength t
  obtain ⟨G, hG, hGprice, hGread⟩ := hFree S A B hb hL hbb strength t
  let rep := @signedFreeNativeEnergyRep b
  obtain ⟨D, hT, hTprice, hTread⟩ := physicalTrace_nativeStage_cutoff S₀ F β hβ K hK
    hInactive basis rep signedFreeNativeEnergyRep_valid signedFreeNativeEnergyRep_energy_valid
    (fun z => (signedFreeNativeEnergyRep_norm z).le) signedFreeNativeEnergyRep_add
    signedFreeNativeEnergyRep_smul U white I (fun _ => 1) (fun _ => 0)
    contDiff_const contDiff_const
  let price := signedFreeNativeTracePrice (max C₁ C₂) b L strength t
  refine ⟨U, D, G, hU.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hPrice (le_max_left _ _))) (by norm_num)), ?_, hG, ?_, ?_,
    fun x => (hUread x).1, ?_⟩
  · dsimp only [I, Function.comp_def, ContinuousLinearMap.id_apply] at hT
    simp only [one_pow] at hT
    exact hT
  · intro z
    have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hI₂ : ‖I‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg I) hI
    have h := hTprice z
    have hSlope (i k) : 0 ≤ (D i k).slopePrice U z := by
      unfold PhysicalTraceSummand.slopePrice
      positivity [(D i k).firstNonneg, (D i k).secondNonneg]
    have hSecond (i k) : 0 ≤ (D i k).secondPriceBound U z := by
      unfold PhysicalTraceSummand.secondPriceBound
      positivity [(D i k).firstNonneg, (D i k).secondNonneg]
    dsimp only [I, Function.comp_def, ContinuousLinearMap.id_apply] at h
    norm_num only [norm_one, one_pow, Pi.zero_apply, norm_zero, mul_zero, zero_mul,
      zero_add, add_zero, iteratedFDeriv_succ_const, one_mul, zero_pow, ne_eq,
      Nat.reduceEqDiff, div_eq_inv_mul] at h
    let T (w : E) := (1 / 2 : ℝ) * ∑ i, ∑ k, (D i k).integral U w
    let C₀ := ∑ i, ∑ k, (D i k).valuePrice U z
    let C₁ := ∑ i, ∑ k, (D i k).slopePrice U z
    let C₂ := ∑ i, ∑ k, (D i k).secondPriceBound U z
    let d := ‖fderiv ℝ (fun _ : E => (1 : ℝ)) z‖
    have h' : ‖T z‖ ≤ 1 / 2 * C₀ ∧
        ‖fderiv ℝ T z‖ ≤ (d * C₀ + 1 / 2 * C₁) * ‖I‖ ∧
        ‖iteratedFDeriv ℝ 2 T z‖ ≤
          (1 / 2 * C₂ + 2 * d * C₁ + d ^ 2 * C₀) * ‖I‖ ^ 2 := h
    have hd : d = 0 := by
      have h0 : fderiv ℝ (fun _ : E => (1 : ℝ)) z = (0 : E →L[ℝ] ℝ) :=
        fderiv_const_apply 1
      exact (congrArg norm h0).trans (norm_zero (E := E →L[ℝ] ℝ))
    simp only [hd, zero_mul, mul_zero, zero_add, add_zero, zero_pow (by decide : 2 ≠ 0)] at h'
    refine ⟨h'.1, h'.2.1.trans (mul_le_of_le_one_right ?_ hI),
      h'.2.2.trans (mul_le_of_le_one_right ?_ hI₂)⟩
    · exact mul_nonneg (by norm_num) <|
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hSlope i k
    · exact mul_nonneg (by norm_num) <|
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hSecond i k
  · intro z
    have h₂ := hPrice (le_max_right C₁ C₂)
    obtain ⟨h₀, h₁, h₂'⟩ := hGprice z
    exact ⟨h₀.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)),
      h₁.trans (by gcongr), h₂'.trans (by gcongr)⟩
  · intro x hIn hExt z w entry
    have hT0 := hTread z w (frameRep x) hBand (signedFreeNativeEnergyRep_read x)
      (physicalTraceBandScreen_high x) hIn hExt
    have hT1 : HasSum (fun n => entry (physicalTraceWhiteIndex n))
        ((1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z) := by
      dsimp only [I, Function.comp_def, ContinuousLinearMap.id_apply] at hT0
      simp only [hWhite, one_pow, ← mul_assoc,
        show (1 / 2 : ℝ) * (4 : ℝ)⁻¹ = 1/8 by norm_num] at hT0
      exact hT0
    have hOnProd : HasSum entry ((1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z) :=
      physicalTraceWhiteIndex.hasSum_iff.mp hT1
    have hT2 : HasSum (fun i => entry (i, false) + entry (i, true))
        ((1/2 : ℝ) * ∑ i, ∑ k, (D i k).integral U z) := by
      simpa only [Fintype.sum_bool, add_comm (entry (_, true)) (entry (_, false))] using
        hOnProd.prod_fiberwise (fun i => hasSum_fintype (fun a : Bool => entry (i, a)))
    have hF := hGread x
    change HasSum (normalTracePairDiagonal (t • physicalWickShear
      (signedFreeNativeWickForm A (zero_lt_one.trans_le hL) strength (frameRep x)))
      (nativeWeight_measurable S) (Real.sqrt_nonneg _) (nativeWeight_bound S) B) (G z) at hF
    rw [← (hUread x).1] at hF
    exact hT2.add hF

end QG.Scalar.Fields
