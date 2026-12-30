import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedAffineIncrementWeights
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedDevelopedSourceOrbit
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOldSourceUniqueness
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedStationaryEntranceWeights
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffinePhysicalMatch
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferGerms

/-! Transfer the affine first-flight weights to the retained reopening densities. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

set_option maxHeartbeats 6500000 in
/-- One analytic neighborhood at order 20 suffices for every finite
weight of the literal reopening sources. The high-rate hypothesis is
on the same global affine comparison that supplies the physical offer. -/
theorem eventually_carrierReopening_source_weights_of_global_affine_rates
    (c : Constants) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hη₁ : η < 1) :
    ∀ᶠ S : ℝ in atTop,
    ∀ {P : ReducedTaylorData c} {M : ReducedMassTaylor} {Q ρ : ℝ}
      {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
      {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState},
      0 < ρ → CarrierUncutComparison S B U u →
      (∀ i j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (a j)) l) →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ j, modeSourceNorm 20 1 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B * weakScale S^2)) →
      (∀ j m, modeSourceNorm m 1 (sourceDensity 2 (a j)) < ∞) →
      CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state →
      (∀ m, ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
        eLpNorm (cylinderWeightedMode m (fun l ξ => U.state t (.inr k) (l,ξ))) 2
          phaseFrequencyMeasure ≤ H) →
      (∀ θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice ((U.development θ).1 p)) →
      ∀ {t : ℝ}, t+1 ∈ Ioo (-ρ) ρ →
      ∀ {F : ℝ → Development},
      (∀ θ x, (U.development θ).1 =ᶠ[𝓝 (t+1,x)] (F θ).1 ∧
        (U.development θ).2 =ᶠ[𝓝 (t+1,x)] (F θ).2) →
      ∀ {α κ : ℝ} {J : ℝ≥0∞} {v : CarrierData},
      ∀ (A : CarrierOfferFourierReopening c S Q α κ J v
        (fun θ => carrierCanonicalDevelopment (F θ)) t), J < ∞ →
      (∀ m j, modeSourceNorm m 1 (A.values j) < ∞) ∧
      (∀ m j, modeSourceNorm m 1 (A.rates j) < ∞) ∧
      (∀ m j, modeSourceNorm m 2 (A.rates j) < ∞) := by
  obtain ⟨ε,hε,hDevelop⟩ := exists_developedModeSource_all_weights c 20
  obtain ⟨K,hK,hLoss⟩ := exists_developedSource_cylinderL2_constant
  let L := ENNReal.ofReal B + K
  have hL : L < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hK⟩
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have hef : e < ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
  have heR : 0 < e.toReal := ENNReal.toReal_pos he.ne' hef.ne
  have hSmall : Tendsto (fun S : ℝ => L.toReal * (S^η * weakScale S^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_carrierOffer_quadratic hη₁).const_mul L.toReal
  filter_upwards [hSmall.eventually_le_const heR,eventually_ge_atTop (1 : ℝ)] with S hSmall hS
  intro P M Q ρ a v₀ U u hρ C hGrad ha hA hAh hOrd hRate hADM t ht G hGerm α κ J v A hJ
  let τ := t+1
  have ht' : τ ∈ Icc (-ρ) ρ := Ioo_subset_Icc_self ht
  let F (j : ReducedComponent) := sourceDensity 2 (a j + U.increment τ j)
  let I (j : ReducedComponent) : ModeDensity := fun l ξ => U.state τ (.inl j) (l,ξ)
  let D (k : ReducedRate) : ModeDensity := fun l ξ => U.state τ (.inr k) (l,ξ)
  let b₀ := ENNReal.ofReal (B * weakScale S^2)
  let b₁ := ENNReal.ofReal (S^η * weakScale S^2)
  have hM (z : ReducedState) (l : ℤ) : Measurable (fun ξ => U.state τ z (l,ξ)) :=
    (Lp.stronglyMeasurable (U.state τ z)).measurable.comp (measurable_const.prodMk measurable_id)
  have hEq (j : ReducedComponent) (l : ℤ) : F j l =ᵐ[volume] (sourceDensity 2 (a j) + I j) l := by
    refine (sourceDensity_add 2 _ _ l).trans ?_
    filter_upwards [U.increment_density τ ht' j l] with ξ hξ
    simp only [Pi.add_apply,I,hξ]
  have hbBudget : b₀ + K * b₁ ≤ L * b₁ := by
    unfold L
    rw [add_mul]
    apply add_le_add_left
    change ENNReal.ofReal (B * weakScale S^2) ≤ ENNReal.ofReal B * b₁
    rw [← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg (weakScale S)) (Real.one_le_rpow hS hη)) hB)
  have he' : L * b₁ ≤ e := by
    rw [← ENNReal.ofReal_toReal hL.ne,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_toReal hef.ne]
    exact ENNReal.ofReal_le_ofReal hSmall
  have hb : b₀ + K * b₁ ≤ ε := hbBudget.trans (he'.trans (min_le_left _ _))
  have hFb (j : ReducedComponent) : modeSourceNorm 20 1 (F j) ≤ b₀ + K*b₁ := by
    rw [modeSourceNorm_congr_ae (hEq j)]
    exact (modeSourceNorm_add_le 20 le_rfl _ _).trans (add_le_add (hA j)
      (((le_max_left _ _).trans (hLoss 20 (hM (.inl j)))).trans
        (mul_le_mul_right (hOrd.increment τ ht' j) K)))
  have hFhigh (j : ReducedComponent) (m : ℕ) : modeSourceNorm m 1 (F j) < ∞ := by
    obtain ⟨H,hH,hRate⟩ := hRate (m+2)
    have hi := U.increment_weight_of_time_rate hρ ht j (m+2) hH (fun r hr =>
      hRate r (Ioo_subset_Icc_self (ordConnected_Ioo.uIcc_subset ⟨by linarith,hρ⟩ ht hr)) (0,j))
    rw [modeSourceNorm_congr_ae (hEq j)]
    exact (modeSourceNorm_add_le m le_rfl _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hAh j m,((le_max_left _ _).trans (hLoss m (hM (.inl j)))).trans_lt
        (ENNReal.mul_lt_top hK (hi.trans_lt ENNReal.ofReal_lt_top))⟩)
  have hDhigh (k : ReducedRate) (m : ℕ) :
      max (modeSourceNorm m 1 (D k)) (modeSourceNorm m 2 (D k)) < ∞ := by
    obtain ⟨H,hH,hRate⟩ := hRate (m+2)
    exact (hLoss m (hM (.inr k))).trans_lt (ENNReal.mul_lt_top hK ((hRate τ ht' k).trans_lt hH))
  have hFr (θ : ℝ) (x : Space3) (j : ReducedComponent) :
      evalMode Q (F j) θ x = (U.configurationField θ j (τ,x) : ℂ) := by
    change evalMode Q (F j) θ x = ((evalMode Q (F j) θ x).re : ℂ)
    rw [U.configuration_readout ht' j θ x,
      evalMode_eq_ofReal_re (ha j) θ x,
      evalMode_eq_ofReal_re ((cylinderRealityReflection_eq_iff _).mp (U.real τ ht' (.inl j))) θ x]
    simp
  have hDr (θ : ℝ) (x : Space3) (k : Index) (j : ReducedComponent) :
      evalMode Q (D (k,j)) θ x = ((evalMode Q (D (k,j)) θ x).re : ℂ) :=
    evalMode_eq_ofReal_re ((cylinderRealityReflection_eq_iff _).mp (U.real τ ht' (.inr (k,j)))) θ x
  obtain ⟨H,W,hHm,hWm,hHn,hW₁,hW₂,hHv,hWv⟩ := hDevelop Q F D _ _ _
    (fun j => sourceDensity_measurable 2 _) (fun k => hM (.inr k)) hb hFhigh hFb
    (fun k m => (le_max_left _ _).trans_lt (hDhigh k m))
    (fun k m => (le_max_right _ _).trans_lt (hDhigh k m)) hFr hDr
  have hRead (θ : ℝ) (x : Space3) := by
    let z := fun j => U.configurationField θ j (τ,x)
    have h := hADM θ (τ,x) ⟨ht, mem_univ _⟩
    have hd : (spatialBlock (reducedMetric z)).det ≠ 0 := h.1.det_pos.ne'
    have hN : 0 < ADM.blockLapseSq (reducedMetric z) := Real.sqrt_pos.mp h.2.1
    exact C.developedDensity_selects_actual hGrad θ t x ht
      (fun p hp => ⟨(hADM θ p hp).1,(hADM θ p hp).2.1,(hADM θ p hp).2.2.1⟩)
      (analyticAt_developedLapse z hd hN).differentiableAt
      (fun j => (analyticAt_developedShift z hd j).differentiableAt)
  have hG (θ : ℝ) (x : Space3) := by
    have hMove : Tendsto (fun p : ScalarModel.Four => (p.1+1,p.2)) (𝓝 (t,x)) (𝓝 (τ,x)) :=
      ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousAt
    exact offerDensity_of_germs (c := c) (F := U.canonicalDevelopment θ)
      (G := carrierCanonicalDevelopment (G θ))
      ((hGerm θ x).1.comp_tendsto hMove) ((hGerm θ x).2.comp_tendsto hMove)
  have hTransfer (m : ℕ) :=
    A.old_source_weights_of_readouts hJ m H W hHm hWm
      (fun j => hHn j m) (fun j => hW₁ j m) (fun j => hW₂ j m)
      (fun θ x j => (hHv θ x j).trans
        (congrArg (fun v => (densityValueOffset v j : ℂ)) ((hRead θ x).1.trans (hG θ x).1)))
      (fun θ x j => (hWv θ x j).trans
        (congrArg (fun v : DensityRates => (v.entry j : ℂ)) ((hRead θ x).2.trans (hG θ x).2)))
  exact ⟨fun m => (hTransfer m).1,fun m => (hTransfer m).2.1,fun m => (hTransfer m).2.2⟩


/-- Specialize the transfer to the stationary entrance chosen by both
the affine comparison and the physical first flight. -/
theorem eventually_carrierReopening_source_weights_of_selected_affine_rates
    (c : Constants) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hη₁ : η < 1) :
    ∀ᶠ S : ℝ in atTop,
    ∀ {P : ReducedTaylorData c} {M : ReducedMassTaylor} {Q ρ B₀ : ℝ}
      {d : CarrierData} {a₀ : ℝ → Aux} {a : ReducedComponent → HarmonicLp 1}
      {v₀ : ReducedRate → CylinderL2} {U : CarrierUncutEvolution c P M Q ρ a v₀}
      {u : ℕ → ℝ → CylinderReducedState} {V : ReducedComponent → ModeDensity}
      {G : ReducedRate → ModeDensity},
      0 < ρ → CarrierUncutComparison S B U u →
      ∀ (W : CarrierStationaryWindow c B₀) (E : CarrierEntranceSlice c Q d a₀),
      selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀,E.development) →
      E.AgreesOn V G univ →
      CarrierAffineEntrancePrices P M Q (weakScale S) B a v₀ V G →
      CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state →
      (∀ m, ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
        eLpNorm (cylinderWeightedMode m (fun l ξ => U.state t (.inr k) (l,ξ))) 2
          phaseFrequencyMeasure ≤ H) →
      (∀ θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice ((U.development θ).1 p)) →
      CarrierWholeSpaceSlab c ρ E.development U.development →
      ∀ {F : ℝ → Development}, CarrierWholeSpaceSlab c ρ E.development F →
      ∀ {t : ℝ}, t+1 ∈ Ioo (-ρ) ρ →
      ∀ {α κ : ℝ} {J : ℝ≥0∞} {v : CarrierData},
      ∀ (A : CarrierOfferFourierReopening c S Q α κ J v
        (fun θ => carrierCanonicalDevelopment (F θ)) t), J < ∞ →
      (∀ m j, modeSourceNorm m 1 (A.values j) < ∞) ∧
      (∀ m j, modeSourceNorm m 1 (A.rates j) < ∞) ∧
      (∀ m j, modeSourceNorm m 2 (A.rates j) < ∞) := by
  filter_upwards [eventually_carrierReopening_source_weights_of_global_affine_rates c hB hη hη₁]
    with S hWeights
  intro P M Q ρ B₀ d a₀ a v₀ U u V G hρ C W E hKey hTrace hPrice hOrd hRate hADM hU F hF
    t ht α κ J v A hJ
  exact hWeights hρ C hPrice.gradient hPrice.valueReality
    (fun j => (modeSourceNorm_order_mono (by decide : 20 ≤ 44) 1 _).trans (hPrice.valuePrice j))
    (hPrice.value_weights_of_selected W E hKey hTrace) hOrd hRate hADM ht
    (fun θ x => hU.germs_of_common_entrance hρ hF θ (t+1,x) ⟨ht,mem_univ _⟩) A hJ

end QG.Scalar.Geometry.AuxiliaryPrice
