import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutADM

/-! The global ordinary order-44 increment and the frozen Fourier value
supply the same near-flat ADM chart on the entire slab. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence
open private measurable_cylinderL2Density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

set_option maxRecDepth 5500 in
set_option maxHeartbeats 6500000 in
theorem eventually_carrierAffine_adm_of_ordinary_fortyFour {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hη₁ : η < 1) :
    ∀ᶠ S : ℝ in atTop, ∀ {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
      {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
      (U : CarrierUncutEvolution c P M Q ρ a v₀),
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      (∀ j, modeSourceNorm 0 1 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B * weakScale S^2)) →
      CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state →
      ∀ θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice ((U.development θ).1 p) := by
  obtain ⟨r,hr,hNear⟩ := exists_carrierNearFlat_adm
  obtain ⟨K,hK,hBudget⟩ := exists_developedSource_cylinderL2_constant
  let N := ‖(auxFourierNormalization : ℂ)‖ₑ
  let J := (N * (ENNReal.ofReal B + K)).toReal
  have hN : N < ∞ := enorm_lt_top
  have hJ : N * (ENNReal.ofReal B + K) < ∞ :=
    ENNReal.mul_lt_top hN (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hK⟩)
  have hSmall : Tendsto (fun S : ℝ => J * (S^η * weakScale S^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_carrierOffer_quadratic hη₁).const_mul J
  filter_upwards [eventually_ge_atTop (1 : ℝ),hSmall.eventually_lt_const hr] with S hS hSmall
  intro c P M Q ρ a v₀ U hSym hBase hOrd θ p hp
  have ht := Ioo_subset_Icc_self hp.1
  let z j := U.configurationField θ j p
  let I := ENNReal.ofReal (S^η * weakScale S^2)
  have hI : ENNReal.ofReal (B * weakScale S^2) ≤ ENNReal.ofReal B * I := by
    rw [← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hS hη)) hB)
  have hz : ‖z‖ < r := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ J * (S^η * weakScale S^2))).mpr ?_) hSmall
    intro j
    let f : ModeDensity := fun l ξ => U.state p.1 (.inl j) (l,ξ)
    have hf : ∀ l, Measurable (f l) := measurable_cylinderL2Density _
    have hf₁ : modeSourceNorm 0 1 f ≤ K * I := (le_max_left _ _).trans
      ((hBudget 0 hf).trans (mul_le_mul' le_rfl ((eLpNorm_weightedCylinder_mono 2 22
        (by decide) (U.state p.1 (.inl j))).trans (hOrd.increment _ ht j))))
    have hbase := evalMode_enorm_le (s := 0) Q θ p.2
      (fun l => (sourceDensity_measurable 2 (a j) l).aestronglyMeasurable)
    have hinc := evalMode_enorm_le (s := 0) Q θ p.2 (fun l => (hf l).aestronglyMeasurable)
    have hEval : ‖evalMode Q (sourceDensity 2 (a j)) θ p.2 + evalMode Q f θ p.2‖ₑ ≤
        ENNReal.ofReal (J * (S^η * weakScale S^2)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hJ.ne]
      refine (enorm_add_le _ _).trans ((add_le_add
        (hbase.trans (mul_le_mul' le_rfl ((hBase j).trans hI)))
        (hinc.trans (mul_le_mul' le_rfl hf₁))).trans_eq ?_)
      simp only [add_mul,mul_add,mul_assoc,N,I]
    dsimp only [z,CarrierUncutEvolution.configurationField]
    rw [U.configuration_readout ht]
    refine (Complex.abs_re_le_norm _).trans ?_
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rwa [ofReal_norm]
  obtain ⟨hPos,hN₀,_,hAssemble,hDet,hVel⟩ := hNear z hz
    (fun i j => U.configuration_symmetric hSym ht θ p.2 i j)
  exact ⟨hPos,(by norm_num : (0 : ℝ) < 1/2).trans hN₀,hAssemble,hDet,hVel⟩

end QG.Scalar.Geometry.AuxiliaryPrice
