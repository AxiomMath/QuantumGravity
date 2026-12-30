import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalization

/-! Fixed-order price propagation for the literal localized correction. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule r)
open NativeStageDifferentiation
open private nativeAnnularPower_smooth nativeNormalizerFloor nativeNormalizerFloor_smooth
  nativeNormalizerFloor_le nativeEnergyPlateau nativeEnergyPlateau_smooth nativeEnergyPlateau_zero from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalization
open private physicalTraceNativeCorrection_contDiff from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeCorrection
open private tubeRatio_subpower_const tubeRatio_subpower_mul tubeRatio_subpower_sum
  tubeRatio_quotient_subpower from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}
private abbrev E (s : Schedule) (j : ℕ) := SignedFreeNativeEnergy (s.band j)

private theorem cutoffProduct_price {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) {f g : X → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hg : ContDiffOn ℝ 2 g U) {L D : ℕ → ℝ} (hL₀ : ∀ n, 0 ≤ L n)
    (hL : ∀ n ≤ 2, ∀ z ∈ U, ‖iteratedFDeriv ℝ n f z‖ ≤ L n)
    (hD : ∀ n ≤ 2, ∀ z ∈ U, ‖iteratedFDeriv ℝ n g z‖ ≤ D n)
    (n : ℕ) (hn : n ≤ 2) (z : X) (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ n (fun w => f w * g w) z‖ ≤ regularHeatCutoffExtensionBound L D n := by
  have hProduct := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hz (n := n) (by exact_mod_cast hn)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hz] at hProduct
  refine hProduct.trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hm := mul_le_mul (hL i (hi'.trans hn) z hz) (hD (n - i) ((Nat.sub_le _ _).trans hn) z hz)
    (norm_nonneg _) (hL₀ i)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (n.choose i))

private theorem cutoffProduct_price_nonneg (L D : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n)
    (hD : ∀ n, 0 ≤ D n) (n : ℕ) : 0 ≤ regularHeatCutoffExtensionBound L D n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL i)) (hD _)

/-- Product-rule bound for the energy plateau, the annular multiplier and
the complete correction divided by the floored normalizer. -/
def physicalTraceNativeLocalizationPrice (δ A : ℝ) (P M J : ℕ → ℝ) (n : ℕ) : ℝ :=
  regularHeatCutoffExtensionBound P
    (regularHeatCutoffExtensionBound M (regularHeatScheduledQuotientPrice δ A J)) n

/-- Quantitative localization on the full energy chart. The hypotheses
price only the larger ball, and the extension is identically zero on a
neighborhood of every point outside that ball. -/
theorem physicalTrace_nativeLocalizedCorrection_jets (S : Stage s j) (hb : 0 ≤ s.band j)
    (χ : ℝ → ℝ) (F H : E s j → ℝ) {δ R A : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hA : 0 ≤ A)
    (hχ : ContDiff ℝ 4 χ) (hF : ContDiff ℝ 3 F) (hH : ContDiff ℝ 2 H)
    (P M J : ℕ → ℝ) (hP₀ : ∀ n, 0 ≤ P n) (hM₀ : ∀ n, 0 ≤ M n) (hJ₀ : ∀ n, 0 ≤ J n) :
    let U := ball (0 : E s j) (2 * R)
    let Φ (w : E s j) := S.cutoff (physicalTraceNativeAnnularPower S w) / physicalTraceNativeAnnularPower S w ^ 2
    let D := nativeNormalizerFloor δ ∘ physicalTraceNativeNormalizer S
    ContDiffOn ℝ 2 (physicalTraceNativeNormalizer S) U →
    (∀ n ≤ 2, ∀ w ∈ U, ‖iteratedFDeriv ℝ n (nativeEnergyPlateau R) w‖ ≤ P n) →
    (∀ n ≤ 2, ∀ w ∈ U, ‖iteratedFDeriv ℝ n Φ w‖ ≤ M n) →
    (∀ n ≤ 2, ∀ w ∈ U, ‖iteratedFDeriv ℝ n (physicalTraceNativeCorrection hb χ F H) w‖ ≤ J n) →
    (∀ n, 1 ≤ n → n ≤ 2 → ∀ w ∈ U, ‖iteratedFDeriv ℝ n D w‖ ≤ A ^ n) →
    ∀ n ≤ 2, ∀ w, ‖iteratedFDeriv ℝ n (physicalTraceNativeLocalizedCorrection S hb χ F H δ R) w‖ ≤
      physicalTraceNativeLocalizationPrice δ A P M J n := by
  intro U Φ D hD hP hM hJ hProfile
  have hU : IsOpen U := isOpen_ball
  let C := physicalTraceNativeCorrection hb χ F H
  have hC := physicalTraceNativeCorrection_contDiff hb χ F H hχ hF hH
  have hD₂ : ContDiffOn ℝ 2 D U := (nativeNormalizerFloor_smooth δ 2).comp_contDiffOn hD
  obtain ⟨hQ, hQ₀, hQbound⟩ := regularHeatScheduled_quotient_bound hU hC.contDiffOn hD₂ hδ hA
    (fun w _ => nativeNormalizerFloor_le hδ (physicalTraceNativeNormalizer S w)) J hJ₀ hJ hProfile
  have hPhi : ContDiffOn ℝ 2 Φ U :=
    ((cutoff_div_sq_contDiff S 2).comp (nativeAnnularPower_smooth S 2)).contDiffOn
  have hProd := cutoffProduct_price hU hPhi hQ hM₀ hM hQbound
  intro n hn w
  by_cases hw : w ∈ U
  · exact cutoffProduct_price hU (nativeEnergyPlateau_smooth R 2).contDiffOn (hPhi.mul hQ)
      hP₀ hP hProd n hn w hw
  · have hw' : (3 / 2 : ℝ) * R < ‖w‖ := by
      change w ∉ ball (0 : E s j) (2 * R) at hw
      rw [mem_ball_zero_iff, not_lt] at hw
      linarith
    have hev : physicalTraceNativeLocalizedCorrection S hb χ F H δ R =ᶠ[𝓝 w] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw'] with v hv
      exact show physicalTraceNativeLocalizedCorrection S hb χ F H δ R v = 0 by
        rw [physicalTraceNativeLocalizedCorrection, nativeEnergyPlateau_zero hR hv, zero_mul]
    have hzero : iteratedFDeriv ℝ n (physicalTraceNativeLocalizedCorrection S hb χ F H δ R) w = 0 := by
      simpa using (hev.iteratedFDeriv ℝ n).eq_of_nhds
    rw [hzero, norm_zero]
    exact cutoffProduct_price_nonneg P _ hP₀ (cutoffProduct_price_nonneg M _ hM₀ hQ₀) n

private theorem cutoffProduct_subpower {L D : ℕ → ℕ → ℝ} (n : ℕ)
    (hL : ∀ k ≤ n, subpower atTop r (fun j => L j k) 0)
    (hD : ∀ k ≤ n, subpower atTop r (fun j => D j k) 0) :
    subpower atTop r (fun j => regularHeatCutoffExtensionBound (L j) (D j) n) 0 := by
  unfold regularHeatCutoffExtensionBound
  refine tubeRatio_subpower_sum _ fun k hk => ?_
  exact tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _)
    (hL k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))) (hD (n-k) (Nat.sub_le _ _))

/-- Only fixed finite products and sums occur in the cutoff localization,
so the first two global prices remain subpower whenever their inputs do. -/
theorem physicalTrace_nativeLocalizationPrice_subpower
    {δ A : ℕ → ℝ} {P M J : ℕ → ℕ → ℝ} (n : ℕ)
    (hδ : subpower atTop r (fun j => (δ j)⁻¹) 0) (hA : subpower atTop r A 0)
    (hP : ∀ k ≤ n, subpower atTop r (fun j => P j k) 0)
    (hM : ∀ k ≤ n, subpower atTop r (fun j => M j k) 0)
    (hJ : ∀ k ≤ n, subpower atTop r (fun j => J j k) 0) :
    subpower atTop r (fun j => physicalTraceNativeLocalizationPrice (δ j) (A j) (P j) (M j) (J j) n) 0 := by
  apply cutoffProduct_subpower n hP
  intro k hk
  apply cutoffProduct_subpower k (fun i hi => hM i (hi.trans hk))
  intro i hi
  exact tubeRatio_quotient_subpower hδ hA i (fun q hq => hJ q (hq.trans (hi.trans hk)))

end QG.Scalar.Fields
