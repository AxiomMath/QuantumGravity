import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanActualIncrement
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMeanDerivatives

/-! The literal rate increment also bounds every ordinary mean derivative through order twenty. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private axisDerivative axisDerivative_measurable axisDerivative_L1_le axisDerivative_apply
  iteratedDeriv_mean_line from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMeanDerivatives

set_option maxRecDepth 6000
set_option maxHeartbeats 7000000

/-- A weighted L¹ price of the literal difference controls the error
in every covered pure spatial derivative of the physical phase mean. -/
theorem norm_iteratedDeriv_carrierMeanReadout_difference_le
    {f g : ModeDensity} (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (i : Axis) (d : ℕ) (hf₁ : modeSourceNorm d 1 f < ∞) (hg₁ : modeSourceNorm d 1 g < ∞)
    {D : ℝ≥0∞} (hD : D < ∞) (hΔ : modeSourceNorm d 1 (f - g) ≤ D) (x : Space3) :
    ‖iteratedDeriv d (fun r : ℝ => carrierMeanReadout f (x + r • axis i)) 0 -
      iteratedDeriv d (fun r : ℝ => carrierMeanReadout g (x + r • axis i)) 0‖ ≤
      ‖(auxFourierNormalization : ℂ)‖ * D.toReal := by
  have hSub : axisDerivative i d (f - g) =
      axisDerivative i d f - axisDerivative i d g := by
    funext l k
    simp only [axisDerivative_apply,Pi.sub_apply,mul_sub]
  have hfD : Integrable (axisDerivative i d f 0) volume :=
    (modeSourceNorm_L1_integrable
      (fun l => (axisDerivative_measurable i d hf l).aestronglyMeasurable)
      ((axisDerivative_L1_le i d 0 hf).trans_lt (by simpa using hf₁))).1 0
  have hgD : Integrable (axisDerivative i d g 0) volume :=
    (modeSourceNorm_L1_integrable
      (fun l => (axisDerivative_measurable i d hg l).aestronglyMeasurable)
      ((axisDerivative_L1_le i d 0 hg).trans_lt (by simpa using hg₁))).1 0
  rw [iteratedDeriv_mean_line hf i d hf₁,iteratedDeriv_mean_line hg i d hg₁]
  simp only [zero_smul,add_zero,← carrierMeanReadout_sub x hfD hgD,← hSub]
  rw [← toReal_enorm (carrierMeanReadout _ x),
    ← toReal_enorm (auxFourierNormalization : ℂ), ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top hD).ne
  have hm : ∀ l, Measurable ((f-g) l) := fun l => (hf l).sub (hg l)
  refine (carrierMeanReadout_enorm_le x
    ((axisDerivative_measurable i d hm 0).aestronglyMeasurable)).trans ?_
  apply mul_le_mul_right
  exact (axisDerivative_L1_le i d 0 hm).trans (by simpa only [zero_add] using hΔ)

/-- The actual harmonic reopening changes every pure derivative of
its time-rate phase mean through order twenty by at most a quadratic
subpower price. The premise is solely the corresponding old bound. -/
theorem eventually_reopened_signed_mean_derivatives_of_old
    {c : Constants} {J : ℝ≥0∞} (hJ : J < ∞)
    {η ξ α κ : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1/2) (hη : η ≤ α) (hξ : ξ ≤ α)
    (hκ : κ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop,
    ∀ {Q t τ : ℝ} {v : CarrierData}, RestartInput S ξ v →
    ∀ {Z : ℝ → Development} (F : CarrierOfferFourierReopening c S Q η κ J v Z t)
      {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z F.auxiliary B W),
    W < ∞ →
    (∀ θ, HasDensityCauchyJet c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)) t (Z θ)) →
    ∀ (V : ReducedRate → ModeDensity),
    (∀ k l, Measurable (V k l)) → (∀ k, modeSourceNorm 20 1 (V k) < ∞) →
    (∀ θ x k, evalMode Q (V k) θ x = (d4 (carrierField (Z θ) k.2) k.1 (t,x) : ℂ)) →
    ∀ j x i (d : ℕ), d ≤ 20 → ∀ A : ℝ,
    ‖iteratedDeriv d (fun r : ℝ => carrierMeanReadout (V (0,j)) (x + r • axis i)) 0‖ ≤ A →
    ‖iteratedDeriv d (fun r : ℝ => carrierMeanReadout (E.rate (0,j)) (x + r • axis i)) 0‖ ≤
      A + C * (S^α * weakScale S^2) := by
  obtain ⟨D,hD,hChange⟩ := exists_eventually_reopenedFourier_rate_change c hJ hα hα₁ hη hξ hκ
  let N := ‖(auxFourierNormalization : ℂ)‖
  refine ⟨N * D.toReal,by dsimp only [N]; positivity,?_⟩
  filter_upwards [hChange,eventually_ge_atTop (1 : ℝ)] with S hChange hS
  intro Q t τ v hv Z F B W E hW hOld V hV hV₁ hRead j x i d hd A hA
  let X := S^α * weakScale S^2
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  let D' := D * ENNReal.ofReal X
  have hD' : D' < ∞ := ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top
  have hA₁ := ((modeSourceNorm_order_mono hd 1 _).trans (E.rate_bound (0,j) 1 (Or.inl rfl))).trans_lt hW
  have hB₁ := (modeSourceNorm_order_mono hd 1 _).trans_lt (hV₁ (0,j))
  have hΔ := (modeSourceNorm_order_mono hd 1 _).trans (hChange hv F E hW hOld V hV hV₁ hRead (0,j))
  have hError := norm_iteratedDeriv_carrierMeanReadout_difference_le
    (E.rate_measurable (0,j)) (hV (0,j)) i d hA₁ hB₁ hD' hΔ x
  let z := iteratedDeriv d (fun r : ℝ => carrierMeanReadout (E.rate (0,j)) (x + r • axis i)) 0
  let w := iteratedDeriv d (fun r : ℝ => carrierMeanReadout (V (0,j)) (x + r • axis i)) 0
  calc
    ‖z‖ = ‖w + (z - w)‖ := by rw [add_sub_cancel]
    _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
    _ ≤ A + N*D'.toReal := add_le_add hA hError
    _ = _ := by simp only [D',X,ENNReal.toReal_mul,ENNReal.toReal_ofReal hX,mul_assoc]

end QG.Scalar.Geometry.AuxiliaryPrice
