import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedAngularConfiguration
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedAngularRate

/-! The restarted phase rate, at the exact Fourier-selected harmonic entrance. -/

noncomputable section
open Filter QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

private theorem eventually_reopenedOffer_adm_increment_budget (c : Constants)
    {ξ κ ε : ℝ} (hξ : ξ < 1/2) (hκ : κ < 1) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop,
      ∀ {Q : ℝ} {z : AuxiliaryModeGraph Q}, ‖z‖ ≤ carrierReopenRadius S κ →
      ∀ D : ℝ≥0∞, D < ∞ → D ≤ max affineValueConstant affineRateConstant →
        (‖(auxFourierNormalization : ℂ)‖ₑ * (carrierRestartBudget c S ξ + D * ‖z‖ₑ)).toReal ≤
          ε * weakScale S := by
  let N := ‖(auxFourierNormalization : ℂ)‖
  let F := (freeCarrierConstant c).toReal
  let A := (max affineValueConstant affineRateConstant).toReal
  have hA (D : ℝ≥0∞) (hD : D ≤ max affineValueConstant affineRateConstant) : D.toReal ≤ A :=
    ENNReal.toReal_mono (max_lt affineValueConstant_lt_top affineRateConstant_lt_top).ne hD
  have hT : Tendsto (fun S : ℝ =>
      N * (F * (S ^ ξ * weakScale S) + A * (S ^ κ * weakScale S ^ 2 / 14))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div, add_zero] using
      (((tendsto_weakScale_power hξ).const_mul F).add
        (((tendsto_carrierOffer_quadratic hκ).div_const 14).const_mul A)).const_mul N
  filter_upwards [eventually_ge_atTop (1 : ℝ),hT.eventually_le_const hε] with S hS hSmall
  intro Q z hzρ D hD hDA
  have hμ := weakScale_nonneg hS
  have hP : 0 ≤ weakScale S ^ 2 * S ^ ξ :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hS) _)
  rw [carrierRestartBudget, ENNReal.toReal_mul, ENNReal.toReal_add
    (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top).ne
    (ENNReal.mul_lt_top hD (enorm_lt_top (x := z))).ne]
  simp only [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal hP]
  change N * (F * (weakScale S ^ 2 * S ^ ξ) + D.toReal * ‖z‖) ≤ _
  calc
    _ ≤ N * (F * (weakScale S ^ 2 * S ^ ξ) + A * carrierReopenRadius S κ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul (hA D hDA) hzρ (norm_nonneg _) ENNReal.toReal_nonneg)) (norm_nonneg _)
    _ = N * (F * (S ^ ξ * weakScale S) + A * (S ^ κ * weakScale S ^ 2 / 14)) * weakScale S := by
      unfold carrierReopenRadius
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall hμ

/-- With the actual affine configuration and the original sharp phase
rate supplied, the exact harmonic restart has a sharp angular rate.
The eventual scale precedes the offer, restart and phase. -/
theorem exists_eventually_reopenedFourier_angular_rates (c : Constants)
    {J : ℝ≥0∞} (hJ : J < ∞) {C₀ η ξ κ : ℝ}
    (hC₀ : 0 ≤ C₀) (hη : η < 1) (hξ : ξ < 1/2) (hκ : κ < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop,
      ∀ {Q t τ : ℝ} {v : CarrierData} (_hv : RestartInput S ξ v)
        {Z : ℝ → Development} {z : AuxiliaryModeGraph Q}
        (_hz : z ∈ RealAuxiliaryModeGraph 20 Q) (_hzρ : ‖z‖ ≤ carrierReopenRadius S κ)
        {B W : ℝ≥0∞}
        (E : CarrierReopenedFourierEntrance c Q t τ v Z
          (reconstructedAux Q (fun j => graphDensity 20 (z j))) B W)
        (_hConfig : CarrierDevelopedOfferConfiguration Q S η J Z t)
        (θ : ℝ) (x : Space3),
        (∀ φ, ‖fun j => carrierField (Z φ) j (t,x)‖ < δ) →
        (∀ φ, ∀ᶠ p in 𝓝 (t,x), ((Z φ).1 p).IsSymm) →
        (∀ φ j, DifferentiableAt ℝ (carrierField (Z φ) j) (t,x)) →
        (∀ k : ReducedRate, |d4 (carrierField (Z θ) k.2) k.1 (t,x)| ≤ C₀ * weakScale S) →
        (∀ k : ReducedRate, ∃ R, HasDerivAt
          (fun φ => d4 (carrierField (Z φ) k.2) k.1 (t,x)) R θ ∧ |R| ≤ C₀ * weakScale S) →
        ∀ k : ReducedRate, ∃ d,
          HasDerivAt (fun φ => d4 (carrierField (E.extension φ) k.2) k.1 (τ,x)) d θ ∧
          |d| ≤ C * weakScale S := by
  obtain ⟨δ,C,hδ,hC,hAngular⟩ := exists_reopenedFourier_angular_rates c hC₀
  refine ⟨δ,C,hδ,hC,?_⟩
  filter_upwards [eventually_carrierOffer_configuration_angular hJ hη,
    eventually_reopenedOffer_adm_increment_budget c hξ hκ (by norm_num : (0 : ℝ) < 1),
    weakScale_tendsto_zero.eventually_le_const (lt_min hδ zero_lt_one),eventually_ge_atTop (1 : ℝ)]
    with S hConfig hIncr hμ hS
  intro Q t τ v hv Z z hz hzρ B W E hRaw θ x hSmall hSym hDiff hG hG'
  have hVB := hIncr hzρ affineValueConstant affineValueConstant_lt_top (le_max_left _ _)
  have hWB := hIncr hzρ affineRateConstant affineRateConstant_lt_top (le_max_right _ _)
  simp only [one_mul] at hVB hWB
  obtain ⟨hV,hW⟩ := reopenedOffer_pointwise_adm_increments (s := 20) (by decide) (by decide)
    c hv hz (Z θ) t θ x
  obtain ⟨hV',hW'⟩ := reopenedOffer_angular_adm_increments (s := 20) (by decide) (by decide)
    c hv hz Z t θ x
  refine hAngular E θ x (weakScale_nonneg hS) (hμ.trans (min_le_right _ _))
    (hμ.trans (min_le_left _ _)) hSmall hSym hDiff (hConfig hRaw θ x) hG hG'
    (fun i => (hV i).trans hVB) (fun i => (hW i).trans hWB) ?_ ?_
  · intro i
    obtain ⟨d,hd,hB⟩ := hV' i
    exact ⟨d,hd,hB.trans hVB⟩
  · intro i
    obtain ⟨d,hd,hB⟩ := hW' i
    exact ⟨d,hd,hB.trans hWB⟩

end QG.Scalar.Geometry.AuxiliaryPrice
