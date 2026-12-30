import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeNormalizerFloorPrice

/-! Global value, slope and Hessian bounds for the literal correction. -/

noncomputable section

open Filter Metric
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson QG.Scalar.Fields QG.Scalar.Geometry Canonical.BH.FractionSymbol
open private tubeRatio_subpower_const from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

/-- The paid radius-four chart and the floored normalizer transfer all
three raw prices to global bounds on the literal radius-two localization. -/
theorem lineLocalizedCorrection_second_price {s : Schedule} (S : ∀ j, Stage s j)
    (hb : ∀ j, 0 ≤ s.band j) (χ : ℕ → ℝ → ℝ)
    (F H : ∀ j, SignedFreeNativeEnergy (s.band j) → ℝ)
    (hχ : ∀ j, ContDiff ℝ 4 (χ j)) (hF : ∀ j, ContDiff ℝ 3 (F j))
    (hH : ∀ j, ContDiff ℝ 2 (H j))
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) (hδ₁ : ∀ j, δ j ≤ 1)
    (B : ∀ j, NativeCollarBankCostThrough 4 (S j) 4)
    (hδslow : subpower atTop r (fun j => (δ j)⁻¹) 0)
    (hEdge : subpower atTop r (fun j => (S j).edge⁻¹) 0)
    (hProfile : subpower atTop r (fun j => registeredTraceProbePrice (S j)) 0)
    (hProbe : subpower atTop r (fun j => nativeCollarProbePrice (S j)) 0)
    (hAperture : subpower atTop r (fun j => (B j).aperture) 0)
    (hMultiplier : subpower atTop r (fun j => (B j).multiplier) 0) :
    let raw j := physicalTraceNativeCorrection (hb j) (χ j) (F j) (H j)
    let localized j := physicalTraceNativeLocalizedCorrection (S j) (hb j) (χ j) (F j) (H j) (δ j) 2
    ∀ C₀ C₁ C₂ : ℕ → ℝ, subpower atTop r C₀ 0 → subpower atTop r C₁ 0 → subpower atTop r C₂ 0 →
    (∀ j z, |raw j z| ≤ C₀ j) → (∀ j z, ‖fderiv ℝ (raw j) z‖ ≤ C₁ j) →
    (∀ j z, ‖iteratedFDeriv ℝ 2 (raw j) z‖ ≤ C₂ j) →
    (∀ j, ContDiff ℝ 2 (localized j)) ∧ ∃ P₀ P₁ P₂ : ℕ → ℝ,
      (∀ j, 0 ≤ P₀ j ∧ 0 ≤ P₁ j ∧ 0 ≤ P₂ j) ∧
      subpower atTop r P₀ 0 ∧ subpower atTop r P₁ 0 ∧ subpower atTop r P₂ 0 ∧
      (∀ j z, |localized j z| ≤ P₀ j) ∧ (∀ j z, ‖fderiv ℝ (localized j) z‖ ≤ P₁ j) ∧
      (∀ j z, ‖iteratedFDeriv ℝ 2 (localized j) z‖ ≤ P₂ j) := by
  intro raw localized C₀ C₁ C₂ hC₀ hC₁ hC₂ hValue hSlope hSecond
  obtain ⟨C, _, hBankJets⟩ := physicalTrace_nativeLocalizedCorrection_bank_jets
  obtain ⟨L, hL, hFloor⟩ := physicalTrace_nativeNormalizerFloor_price
  have hRadius : (2 : ℝ) * 2 = 4 := by norm_num
  let bank (j : ℕ) : NativeCollarBankCostThrough 2 (S j) (2 * 2) :=
    ⟨(B j).aperture, (B j).multiplier, (B j).apertureNonneg, (B j).multiplierNonneg,
      fun n hn hn₂ => (B j).apertureJet n hn (hn₂.trans (by decide)),
      fun n hn u hu => (B j).multiplierJet n (hn.trans (by decide)) u (hRadius ▸ hu)⟩
  let K j := physicalTraceNativeNormalizerBallPrice (S j).edge (registeredTraceProbePrice (S j))
    4 (bank j).aperture (nativeCollarProbePrice (S j))
  let A j := 8 * L * (K j + 1) * ((δ j)⁻¹ * K j) ^ 2
  let J (j : ℕ) : ℕ → ℝ
    | 0 => C₀ j
    | 1 => C₁ j
    | _ + 2 => C₂ j
  let P j := physicalTraceNativeLocalizationPrice (δ j) (A j) (fun _ => C)
    (fun k => (bank j).multiplier * nativeCollarProbePrice (S j) ^ k) (J j)
  have hJ₀ (j n : ℕ) : 0 ≤ J j n := by
    rcases n with _ | _ | n
    · exact (abs_nonneg _).trans (hValue j 0)
    · exact (norm_nonneg (fderiv ℝ (raw j) 0)).trans (hSlope j 0)
    · exact (norm_nonneg (iteratedFDeriv ℝ 2 (raw j) 0)).trans (hSecond j 0)
  have hRaw (j n : ℕ) (hn : n ≤ 2) (z : SignedFreeNativeEnergy (s.band j)) :
      ‖iteratedFDeriv ℝ n (raw j) z‖ ≤ J j n := by
    interval_cases n
    · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, J] using hValue j z
    · simpa only [norm_iteratedFDeriv_one, J] using hSlope j z
    · exact hSecond j z
  have hD (j : ℕ) := physicalTrace_nativeNormalizer_contDiff (S j)
  have hK (j : ℕ) := physicalTrace_nativeNormalizer_ball_envelope (S j) (U := 4) (bank j)
  have hJets (j n : ℕ) (hn : n ≤ 2) (z : SignedFreeNativeEnergy (s.band j)) :
      ‖iteratedFDeriv ℝ n (localized j) z‖ ≤ P j n := by
    refine hBankJets (S j) (hb j) (χ j) (F j) (H j) (hδ j) (R := 2) (A := A j)
      (by norm_num) ?_ (hχ j) (hF j) (hH j) (bank j) (J j) (hJ₀ j) (hD j).contDiffOn
      (fun k hk w _ => hRaw j k hk w) ?_ n hn z
    · have hKj : 1 ≤ K j := (hK j).1
      dsimp only [A]
      positivity
    · intro k hk₁ hk₂ w hw
      exact hFloor (hδ j) (hδ₁ j) (hK j).1 _ (hD j) w
        ((hK j).2 w (hRadius ▸ (mem_ball_zero_iff.mp hw).le)) k hk₁ hk₂
  have hKslow : subpower atTop r K 0 := physicalTrace_nativeNormalizer_ball_envelope_subpower
    hEdge hProfile (tubeRatio_subpower_const 4) hAperture hProbe
  have hAslow : subpower atTop r A 0 := physicalTrace_nativeNormalizerFloor_price_subpower L hδslow hKslow
  have hPslow (n : ℕ) : subpower atTop r (fun j => P j n) 0 := by
    refine physicalTrace_nativeLocalizedCorrection_bank_price_subpower C n hδslow hAslow
      hMultiplier hProbe (fun k _ => ?_)
    rcases k with _ | _ | k
    · exact hC₀
    · exact hC₁
    · exact hC₂
  refine ⟨fun j => ?_, fun j => P j 0, fun j => P j 1, fun j => P j 2, ?_,
    hPslow 0, hPslow 1, hPslow 2, ?_, ?_, ?_⟩
  · exact physicalTrace_nativeLocalizedCorrection_contDiff (S j) (hb j) (χ j) (F j) (H j)
      (hδ j) (by norm_num) (hχ j) (hF j) (hH j) (hD j).contDiffOn
  · intro j
    exact ⟨(norm_nonneg _).trans (hJets j 0 (by decide) 0),
      (norm_nonneg _).trans (hJets j 1 (by decide) 0),
      (norm_nonneg _).trans (hJets j 2 (by decide) 0)⟩
  · intro j z
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJets j 0 (by decide) z
  · intro j z
    simpa only [norm_iteratedFDeriv_one] using hJets j 1 (by decide) z
  · exact fun j z => hJets j 2 le_rfl z

end QG.Scalar.Integration.RegisteredClockBlocks
