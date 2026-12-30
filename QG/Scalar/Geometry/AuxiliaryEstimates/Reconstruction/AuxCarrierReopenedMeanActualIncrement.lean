import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanOldChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanTransfer
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOfferReopen

/-! The old-to-new time-rate increment on the selected reopening graph. -/

noncomputable section
open Filter MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private physicalRateJet from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanRateDifference
open private rateCorrection rateCorrection_norm_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxAffineCarrier
open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

/-- The literal reduced-rate change on the selected cubic reopening
graph has the quadratic subpower price. The old representatives may
be the actual selected affine first-flight rates. -/
theorem exists_eventually_reopenedFourier_rate_change (c : Constants) {J : ℝ≥0∞} (hJ : J < ∞)
    {η ξ α κ : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1/2) (hη : η ≤ α) (hξ : ξ ≤ α)
    (hκ : κ < 1/2) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ S : ℝ in atTop,
      ∀ {Q t τ : ℝ} {v : CarrierData} (_hv : RestartInput S ξ v) {Z : ℝ → Development}
        (F : CarrierOfferFourierReopening c S Q η κ J v Z t)
        {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z F.auxiliary B W)
        (_hW : W < ∞)
        (_hOld : ∀ θ, HasDensityCauchyJet c (fun x => offerDensityValues (Z θ) (t,x))
          (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)) t (Z θ))
        (V : ReducedRate → ModeDensity)
        (_hV : ∀ k l, Measurable (V k l)) (_hV₁ : ∀ k, modeSourceNorm 20 1 (V k) < ∞)
        (_hRead : ∀ θ x k, evalMode Q (V k) θ x = (d4 (carrierField (Z θ) k.2) k.1 (t,x) : ℂ)),
        ∀ k, modeSourceNorm 20 1 (E.rate k - V k) ≤ C * ENNReal.ofReal (S ^ α * weakScale S ^ 2) := by
  obtain ⟨e,C₁,J₁,he,hC₁,hJ₁,hChart⟩ := exists_densityCauchy_rate_difference c 20
  let A := J + freeCarrierConstant c + affineValueConstant + affineRateConstant
  have hA : A < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hJ,freeCarrierConstant_lt_top c⟩,affineValueConstant_lt_top⟩,
    affineRateConstant_lt_top⟩
  let L := J₁ * A + (C₁ * A * A + C₁ * A * A)
  have hL : L < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hJ₁ hA,
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₁ hA) hA,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₁ hA) hA⟩⟩
  let X (S : ℝ) := S ^ α * weakScale S ^ 2
  let Y (S : ℝ) := S ^ α * weakScale S
  have hX : Tendsto (fun S => A * ENNReal.ofReal (X S)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_carrierOffer_quadratic (η := α) (by linarith))
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using
      ENNReal.Tendsto.const_mul h (Or.inr hA.ne)
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hX.eventually_le_const he,
    (tendsto_weakScale_power hα₁).eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    (tendsto_weakScale_power hκ).eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    weakScale_tendsto_zero.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with
      S hS hXS hY₁ hRadius hμ₁
  intro Q t τ v hv Z F B W E hW hOld V hV hV₁ hRead k
  let μ := weakScale S
  let b := carrierRestartBudget c S ξ
  let ρ := carrierReopenRadius S κ
  let U := changedCarrierValues c v F.values
  let T := changedCarrierRates c v F.rates
  let H := affineCarrierValues 20 U F.graph
  let P := affineCarrierRates 20 T F.graph
  let h := A * ENNReal.ofReal (X S)
  let w := A * ENNReal.ofReal (Y S)
  have hμ := weakScale_nonneg hS
  have hX₀ : 0 ≤ X S := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hS) _) (sq_nonneg _)
  have hY₀ : 0 ≤ Y S := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hS) _) hμ
  have hXY : X S ≤ Y S := mul_le_mul_of_nonneg_left
    (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁ hμ)
    (Real.rpow_nonneg (zero_le_one.trans hS) _)
  have hbX : μ^2 * S^ξ ≤ X S := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS hξ) (sq_nonneg _)
  have hρX : ρ ≤ X S := by
    calc
      _ = μ ^ 2 * (S ^ κ * μ) / 14 := by dsimp only [ρ,carrierReopenRadius,μ]; ring
      _ ≤ μ ^ 2 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 14)]
        exact (mul_le_of_le_one_right (sq_nonneg μ) hRadius).trans
          (le_mul_of_one_le_right (sq_nonneg μ) (by norm_num))
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg μ) (Real.one_le_rpow hS hα)
  have hzX : ‖F.graph‖ₑ ≤ ENNReal.ofReal (X S) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (F.graph_bound.trans hρX)
  have hb : b ≤ freeCarrierConstant c * ENNReal.ofReal (X S) :=
    mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hbX)
  have hOldV : carrierOfferValueBudget J S η ≤ J * ENNReal.ofReal (X S) :=
    mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS hη) (sq_nonneg _)))
  have hOldW : carrierOfferRateBudget J S η ≤ J * ENNReal.ofReal (Y S) :=
    mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS hη) hμ))
  have hh : h < ∞ := ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top
  have hw : w < ∞ := ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top
  have hJVA : J + freeCarrierConstant c + affineValueConstant ≤ A := le_self_add
  have hJWA : J + freeCarrierConstant c + affineRateConstant ≤ A :=
    add_le_add le_self_add le_rfl
  obtain ⟨hFreeV,hFreeW,_⟩ := RestartInput_freeBudgets (s := 20) (by decide) c hv
  have hHm := affineCarrierValues_measurable (s := 20) (H := U)
    (fun i l => (F.values_measurable i l).add (carrierFreeValues_measurable c v i l)) F.graph
  have hPm := affineCarrierRates_measurable (s := 20) (W := T)
    (fun i l => (F.rates_measurable i l).add (carrierFreeRates_measurable c 0 v i l)) F.graph
  have hFVal i : modeSourceNorm 20 1 (F.values i) ≤ h :=
    (F.values_bound i).trans (hOldV.trans (mul_le_mul' (le_self_add.trans (le_self_add.trans hJVA)) le_rfl))
  have hFRate i : modeSourceNorm 20 1 (F.rates i) ≤ w :=
    (F.rates_one_bound i).trans (hOldW.trans (mul_le_mul' (le_self_add.trans (le_self_add.trans hJWA)) le_rfl))
  have hH i : modeSourceNorm 20 1 (H i) ≤ h := by
    calc
      _ ≤ modeSourceNorm 20 1 (U i) + affineValueConstant * ‖F.graph‖ₑ :=
        affineCarrierValues_bound F.graph i
      _ ≤ (J * ENNReal.ofReal (X S) + freeCarrierConstant c * ENNReal.ofReal (X S)) +
          affineValueConstant * ENNReal.ofReal (X S) := by
        exact add_le_add ((modeSourceNorm_add_le 20 le_rfl _ _).trans
          (add_le_add ((F.values_bound i).trans hOldV) ((hFreeV i).trans hb)))
          (mul_le_mul' le_rfl hzX)
      _ ≤ h := by
        rw [← add_mul,← add_mul]
        exact mul_le_mul' hJVA le_rfl
  have hYe : ENNReal.ofReal (X S) ≤ ENNReal.ofReal (Y S) := ENNReal.ofReal_le_ofReal hXY
  have hP i : modeSourceNorm 20 1 (P i) ≤ w := by
    calc
      _ ≤ modeSourceNorm 20 1 (T i) + affineRateConstant * ‖F.graph‖ₑ :=
        affineCarrierRates_bound F.graph i (Or.inl rfl)
      _ ≤ (J * ENNReal.ofReal (Y S) + freeCarrierConstant c * ENNReal.ofReal (Y S)) +
          affineRateConstant * ENNReal.ofReal (Y S) := by
        exact add_le_add ((modeSourceNorm_add_le 20 le_rfl _ _).trans
          (add_le_add ((F.rates_one_bound i).trans hOldW) ((hFreeW i).trans (hb.trans
            (mul_le_mul' le_rfl hYe))))) (mul_le_mul' le_rfl (hzX.trans hYe))
      _ ≤ w := by
        rw [← add_mul,← add_mul]
        exact mul_le_mul' hJWA le_rfl
  have hD i : modeSourceNorm 20 1 (P i - F.rates i) ≤ h := by
    have heq : P i - F.rates i = carrierFreeRates c 0 v i + rateCorrection 20 F.graph i := by
      unfold P T affineCarrierRates changedCarrierRates
      abel
    rw [heq]
    refine ((modeSourceNorm_add_le 20 le_rfl _ _).trans (add_le_add ((hFreeW i).trans hb)
      ((rateCorrection_norm_le F.graph i (Or.inl rfl)).trans (mul_le_mul' le_rfl hzX)))).trans ?_
    rw [← add_mul]
    apply mul_le_mul' _ le_rfl
    calc
      _ ≤ J + (freeCarrierConstant c + affineRateConstant) := le_add_self
      _ = J + freeCarrierConstant c + affineRateConstant := (add_assoc _ _ _).symm
      _ ≤ A := hJWA
  have hReadNew (θ : ℝ) (x : Space3) :=
    evalMode_changedCarrier_physical (by decide : 1 ≤ 20) c hv F.values F.rates F.values_measurable
      F.rates_measurable (fun i => (hFVal i).trans_lt hh) (fun i => (hFRate i).trans_lt hw)
      F.graph_real θ x _ _ (F.values_readout θ x) (F.rates_readout θ x)
  have hMode := hChart (Q := Q) (H := F.values) (H' := H) (W := F.rates) (W' := P)
    (R := V) (R' := E.rate) hXS hw F.values_measurable hHm F.rates_measurable hPm
    hFVal hH hFRate hP hD F.values_readout (fun θ x => (hReadNew θ x).1) F.rates_readout
    (fun θ x => (hReadNew θ x).2) k (hV k) (E.rate_measurable k) (hV₁ k)
    ((E.rate_bound k 1 (Or.inl rfl)).trans_lt hW)
    (fun θ x => (hRead θ x k).trans (congrArg Complex.ofReal (((hOld θ).reduced_readouts x).2 k)))
    (fun θ x => (E.rate_read θ x k).trans
      (congrArg Complex.ofReal (((E.jet θ).reduced_readouts x).2 k)))
  refine hMode.trans ?_
  have hwA : w ≤ A := by
    have he : ENNReal.ofReal (Y S) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hY₁
    exact mul_le_of_le_one_right bot_le he
  calc
    _ ≤ J₁ * h + (C₁ * h * A + C₁ * h * A) := by gcongr
    _ = _ := by simp only [L,h,X,add_mul]; ac_rfl

end QG.Scalar.Geometry.AuxiliaryPrice
