import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedProjected
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedMeanCompression
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedFiniteness
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedCommutedMean

/-! The established first-flight estimates supply the commuted forcing on their actual cutoff family. -/

noncomputable section
open Filter MeasureTheory Set Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private density density_measurable meanPrice from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedMeanRows
open private eLpNorm_weightedCylinder_mono from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private ordinaryCylinder_eq_rescaled_one from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedFiniteness
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

set_option maxRecDepth 6500
set_option maxHeartbeats 7500000

/-- The signed order-eleven Kirchhoff source price on the selected first
flight. The old high price is used with a sufficiently small exponent. -/
theorem exists_eventually_firstFlight_commuted_forcing_budget {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B η α : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hηα : 2*η ≤ α) (hα : α < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop,
    ∀ {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
      {V : ReducedComponent → ModeDensity} {G : ReducedRate → ModeDensity}
      {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState},
    CarrierAffineEntrancePrices P M Q (weakScale S) B a v₀ V G →
    CarrierUncutComparison S B U u →
    (∀ᶠ n : ℕ in atTop, CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) (u n)) →
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Ioo (-ρ) ρ, ∀ j x i (d : ℕ), d ≤ 11 →
      let H := fun _ : ℝ => carrierCutAxisJet n i d
        (cylinderCompressedWaveForcing P M 2 n Q a (u n t) j +
          ∑ b : Axis, cylinderCutDerivative Q n b (v₀ (b.succ,j)))
      |carrierRealMean n H 0 x| ≤ C*(S^α * weakScale S^2) ∧
        ‖carrierCutRealMeanGradient n H (0,x)‖ ≤ C*(S^α * weakScale S^2) := by
  obtain ⟨δ,K,hδ,hK,hMean⟩ := exists_meanPrice_projected_actual_flatSource_le P 2 (by decide)
  obtain ⟨Δ,hΔ,hFinite⟩ := exists_flatSource_ordinary_bound_with_entrance P 2 8 (by decide)
  obtain ⟨J,hJ,hPrice⟩ := exists_developedSource_cylinderL2_constant
  let J₀ := J.toReal
  let D := 1+B+J₀*B+2*J₀
  let A := K.toReal*(D^2+B)
  let N := ‖(auxFourierNormalization : ℂ)‖
  let C := 3*N*(A+1)
  have hJ₀ : 0 ≤ J₀ := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hC : 0 ≤ C := by dsimp only [C,N]; positivity
  let δ₀ := min δ (Δ/2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (ENNReal.div_pos hΔ.ne' (by norm_num))
  have hη' : η < 1/2 := by linarith
  have hSmall : Tendsto (fun S : ℝ => ENNReal.ofReal (D*(S^η*weakScale S))) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_weakScale_power hη').const_mul D)
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using h
  refine ⟨C,hC,?_⟩
  filter_upwards [hSmall.eventually_lt_const hδ₀, eventually_gt_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_le_const zero_lt_one] with S hSmall hS hμ₁
  intro Q ρ a v₀ V G U u hEntry hComp hOrd
  let μ := weakScale S
  let R := S^η*μ
  let H₀ := S^α*μ^2
  let h := ENNReal.ofReal (D*R)
  let E := ENNReal.ofReal (2*R)
  let E₀ := ENNReal.ofReal (B*μ)
  let L := ENNReal.ofReal (A*H₀)
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hμ : 0 < μ := by
    dsimp [μ,weakScale]
    exact mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hH₀ : 0 < H₀ := by dsimp only [H₀]; positivity
  have hRμ : μ ≤ R := by
    exact le_mul_of_one_le_left hμ.le (Real.one_le_rpow hS.le hη)
  have hμ₂ : μ^2 ≤ R := (by nlinarith only [mul_nonneg hμ.le (sub_nonneg.mpr hμ₁)] : μ^2 ≤ μ).trans hRμ
  have hhδ : h ≤ δ := hSmall.le.trans (min_le_left _ _)
  have hhΔ : h+h ≤ Δ := by
    have he : h ≤ Δ/2 := hSmall.le.trans (min_le_right _ _)
    rw [← two_mul, mul_comm]
    exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mp he
  have hEnt (m : ℕ) (hm : m ≤ 44) (j : ReducedComponent) :
      modeSourceNorm m 1 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B*μ^2) :=
    (modeSourceNorm_order_mono hm 1 _).trans (hEntry.valuePrice j)
  have hA₀ (j : ReducedComponent) :
      modeSourceNorm 14 1 (carrierMeanMode (sourceDensity 2 (a j))) ≤ ENNReal.ofReal (B*μ^2) :=
    (modeSourceNorm_mean_le 14 1 (sourceDensity_measurable 2 (a j))).trans (hEnt 14 (by decide) j)
  have hAH (m : ℕ) (hm : m ≤ 44) (j : ReducedComponent) :
      modeSourceNorm m 1 (sourceDensity 2 (a j)) ≤ h := by
    refine (hEnt m hm j).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_mul_of_nonneg_left hμ₂ hB).trans (mul_le_mul_of_nonneg_right
      (by dsimp [D]; linarith [mul_nonneg hJ₀ hB]) hR)
  have hV₀ (m : ℕ) (hm : m ≤ 22) (k : ReducedRate) :
      eLpNorm (cylinderWeightedMode m (density (v₀ k))) 2 phaseFrequencyMeasure ≤ E₀ := by
    rw [ordinaryCylinder_eq_rescaled_one]
    exact hEntry.ratePrice 1 zero_le_one le_rfl hm k
  have hG₀ (k : ReducedRate) : modeSourceNorm 13 1 (G k) ≤ h := by
    rw [← modeSourceNorm_congr_ae (cylinder_ae_section (hEntry.rateRep k))]
    refine (le_max_left _ _).trans ((hPrice 13 (density_measurable (v₀ k))).trans
      ((mul_le_mul_right (hV₀ 15 (by decide) k) J).trans ?_))
    rw [← ENNReal.ofReal_toReal hJ.ne, ← ENNReal.ofReal_mul hJ₀]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hRμ (mul_nonneg hJ₀ hB)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hR)
  obtain ⟨J₁,hJ₁,hHigh⟩ := hFinite Q (H := h+h) (E := E) (E₀ := E₀)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩)
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hL : L < ∞ := ENNReal.ofReal_lt_top
  have hKScale : K*(h*h + ENNReal.ofReal (B*μ^2)) ≤ L := by
    rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_mul (mul_nonneg hD hR),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have he : R*R ≤ H₀ := by
      dsimp only [R,H₀]
      rw [show S^η*μ*(S^η*μ) = (S^η*S^η)*μ^2 by ring, ← Real.rpow_add hS₀]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS.le (by linarith)) (sq_nonneg _)
    have hμμ : μ^2 ≤ H₀ := by
      dsimp only [H₀]
      exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hS.le (by linarith))
    dsimp only [A]
    calc
      _ = K.toReal*(D^2*(R*R) + B*μ^2) := by ring
      _ ≤ K.toReal*(D^2*H₀ + B*H₀) := by gcongr
      _ = _ := by ring
  filter_upwards [hComp.reached,hComp.chart,hOrd,
    eventually_carrierCompressed_axis_source_le_of_projected_mean_lowOrder hH₀ hJ₁ hL] with n hReached hChart hOrd hRead
  intro t ht j x i d hd H
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hFit,_,hMass⟩ := hChart t ht'
  obtain ⟨hReached,hCompat⟩ := hReached.2 t ht'
  let w := u n t
  let Z := configurationSources 2 n a w
  have hInc (m : ℕ) (hm : m ≤ 20) (k : ReducedComponent) :
      modeSourceNorm m 1 (density (w (.inl k))) ≤ h := by
    refine (le_max_left _ _).trans ((hPrice m (density_measurable (w (.inl k)))).trans ?_)
    have hb := (eLpNorm_weightedCylinder_mono (m+2) 22 (by omega) (w (.inl k))).trans
      (hOrd.increment t ht' k)
    refine (mul_le_mul_right hb J).trans ?_
    rw [← ENNReal.ofReal_toReal hJ.ne, ← ENNReal.ofReal_mul hJ₀]
    exact ENNReal.ofReal_le_ofReal (by
      have h : S^η * μ^2 ≤ R := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg hμ.le (sub_nonneg.mpr hμ₁)]) (Real.rpow_nonneg hS₀.le _)
      exact (mul_le_mul_of_nonneg_left h hJ₀).trans
        (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [mul_nonneg hJ₀ hB]) hR))
  have hRates (k : ReducedRate) : modeSourceNorm 13 1 (density (w (.inr k))) ≤ h := by
    refine (le_max_left _ _).trans ((hPrice 13 (density_measurable (w (.inr k)))).trans ?_)
    have hb := (eLpNorm_weightedCylinder_mono 15 22 (by decide) (w (.inr k))).trans (hOrd.rate t ht' k)
    refine (mul_le_mul_right hb J).trans ?_
    rw [← ENNReal.ofReal_toReal hJ.ne, ← ENNReal.ofReal_mul hJ₀]
    exact ENNReal.ofReal_le_ofReal (by
      rw [show 2*S^η*μ = 2*R by dsimp only [R]; ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [mul_nonneg hJ₀ hB]) hR)
  have hCfg (k : ReducedComponent) : modeSourceNorm 16 1 (sourceDensity 2 (Z k)) ≤ h+h := by
    have hEq l := (sourceDensity_add 2 (a k) (cylinderCutToSource 2 n (Or.inl rfl) (w (.inl k))) l).trans
      (EventuallyEq.rfl.add (cylinderCutToSource_density 2 n (Or.inl rfl) (w (.inl k)) l))
    change modeSourceNorm 16 1 (sourceDensity 2 (a k + _)) ≤ _
    rw [modeSourceNorm_congr_ae hEq]
    exact (modeSourceNorm_add_le 16 le_rfl _ _).trans
      (add_le_add (hAH 16 (by decide) k) ((modeSourceNorm_cylinderCut_le_of_ae 16 n _ _
        EventuallyEq.rfl).trans (hInc 16 (by decide) k)))
  have hV (k : ReducedRate) : eLpNorm (cylinderWeightedMode 9
      (density (cylinderCut n (w (.inr k))))) 2 phaseFrequencyMeasure ≤ E := by
    rw [hReached.support (.inr k)]
    exact (eLpNorm_weightedCylinder_mono 9 22 (by decide) _).trans (by
      simpa only [E,R,mul_assoc] using hOrd.rate t ht' k)
  obtain ⟨hf,_⟩ := hHigh n a w v₀ j hhΔ hFit hCfg hV (hV₀ 9 (by decide))
  have hSmallMean := hMean n Q a w v₀ G j hhδ hFit
    (modeConjugateSymmetric_configurationSources 2 n a hEntry.valueReality w hReached.real)
    (fun k θ y => reducedTaylor_readout_mem_eball_of_fits P 2 Z hFit Q θ y k)
    (hAH 13 (by decide)) (hInc 13 (by decide)) hRates hG₀ hEntry.rateRep hEntry.gradient
    (fun k q => hCompat q k) (hA₀ j)
  obtain ⟨hF,hGrad⟩ := hRead P M 2 Q a w v₀ j hMass.le hf (hSmallMean.trans hKScale) x i d hd
  have hCost : N*(L.toReal+H₀) ≤ C*H₀ ∧ 3*(N*(L.toReal+H₀)) ≤ C*H₀ := by
    rw [show L.toReal = A*H₀ by exact ENNReal.toReal_ofReal (mul_nonneg hA hH₀.le)]
    dsimp only [C]
    constructor <;> nlinarith only [mul_nonneg (norm_nonneg (auxFourierNormalization : ℂ))
      (mul_nonneg (add_nonneg hA zero_le_one) hH₀.le)]
  exact ⟨hF.trans hCost.1,hGrad.trans hCost.2⟩

end QG.Scalar.Geometry.AuxiliaryPrice
