import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierReceiver
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial

/-! Compactly supported Cauchy data on the literal changed slice. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierBump_mode_norm_eq carrierBump_deriv_mode_norm_eq
  cutoff_norm_lt_top cutoff_deriv_norm_lt_top carrierBump_reality phaseModeDerivative_reality
  from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

/-- Localize the actual order-20 reopened position and time rate by the
same translated bump. Spatial rates are the modulated derivatives of
the localized position. The estimates retain the entrance prices
uniformly in the centre, while all four rates agree on the inner ball. -/
theorem exists_reopenedLocalized_fourier_entrance {rIn rOut : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ K < (∞ : ℝ≥0∞), ∀ (o : Space3) (β : ContDiffBump o),
      β.rIn = rIn → β.rOut = rOut →
      ∀ {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
        {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W),
      B < ∞ → W < ∞ →
      let V (j : ReducedComponent) := localCarrierMode (carrierBumpFourier β) (E.config j)
      let G (k : ReducedRate) := Fin.cases (motive := fun _ => ModeDensity)
        (localCarrierMode (carrierBumpFourier β) (E.rate (0,k.2)))
        (fun i => phaseModeDerivative Q i (V k.2)) k.1
      (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
      (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
      (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 20 q (V j) ≤ K*B) ∧
      (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 20 q (G k) ≤ K*(B+W)) ∧
      ∀ θ x, x ∈ Metric.ball o rIn →
        (∀ j, evalMode Q (V j) θ x = (carrierField (E.extension θ) j (τ,x) : ℂ)) ∧
        (∀ k, evalMode Q (G k) θ x = (d4 (carrierField (E.extension θ) k.2) k.1 (τ,x) : ℂ)) := by
  let β₀ : ContDiffBump (0 : Space3) := ⟨rIn,rOut,hIn,hOut⟩
  let χ₀ := carrierBumpFourier β₀
  let A := max (modeSourceNorm 20 1 (spatialCutMode χ₀)) (modeSourceNorm 20 2 (spatialCutMode χ₀))
  let D i := max (modeSourceNorm 20 1 (spatialCutMode (carrierCutDerivative i χ₀)))
    (modeSourceNorm 20 2 (spatialCutMode (carrierCutDerivative i χ₀)))
  let J := A + ∑ i : Axis, D i
  let K := normalizedProductConstant 20 * J
  have hJ : J < ∞ := ENNReal.add_lt_top.mpr
    ⟨max_lt (cutoff_norm_lt_top β₀ 20 1) (cutoff_norm_lt_top β₀ 20 2),
      ENNReal.sum_lt_top.mpr fun i _ =>
        max_lt (cutoff_deriv_norm_lt_top β₀ 20 1 i) (cutoff_deriv_norm_lt_top β₀ 20 2 i)⟩
  have hK : K < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top) hJ
  refine ⟨K,hK,?_⟩
  intro o β hβIn hβOut c Q t τ v Z a B W E hB hW V G
  let χ := carrierBumpFourier β
  have hχ := χ.continuous.measurable
  have hχD (i : Axis) : Measurable (carrierCutDerivative i χ) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj i).continuous)).measurable.mul hχ
  have hχPrice {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2) :
      modeSourceNorm 20 q (spatialCutMode χ) ≤ J := by
    rw [carrierBump_mode_norm_eq β β₀ hβIn hβOut]
    refine le_trans (b := A) ?_ le_self_add
    rcases hq with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hχDPrice (i : Axis) {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2) :
      modeSourceNorm 20 q (spatialCutMode (carrierCutDerivative i χ)) ≤ J := by
    rw [carrierBump_deriv_mode_norm_eq β β₀ hβIn hβOut]
    refine le_trans (b := D i) ?_ ((Finset.single_le_sum (f := D)
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left bot_le))
    rcases hq with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hVm j := localCarrierMode_measurable hχ (E.config_measurable j)
  have hVr j : ModeConjugateSymmetric (V j) :=
    normalizedModeProduct_reality (carrierBump_reality β) (E.config_reality j)
  have hVPrice j q (hq : q = 1 ∨ q = 2) : modeSourceNorm 20 q (V j) ≤ K*B := by
    refine (localCarrierMode_L1_left hq hχ (E.config_measurable j)).trans ?_
    rw [mul_comm (modeSourceNorm 20 1 (E.config j)), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl (hχPrice hq)) (E.config_bound j)
  refine ⟨hVm,?_,hVr,?_,hVPrice,?_,?_⟩
  · rintro ⟨k,j⟩
    exact Fin.cases (localCarrierMode_measurable hχ (E.rate_measurable _))
      (fun i => phaseModeDerivative_measurable Q i (hVm j)) k
  · rintro ⟨k,j⟩
    exact Fin.cases (normalizedModeProduct_reality (carrierBump_reality β) (E.rate_reality _))
      (fun i => phaseModeDerivative_reality (hVr j) Q i) k
  · rintro ⟨k,j⟩ q hq
    refine Fin.cases ?_ (fun i => ?_) k
    · change modeSourceNorm 20 q (localCarrierMode χ (E.rate (0,j))) ≤ K*(B+W)
      refine (localCarrierMode_L1_right hq hχ (E.rate_measurable _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul' (mul_le_mul' le_rfl (hχPrice (Or.inl rfl)))
        ((E.rate_bound _ q hq).trans (le_add_of_nonneg_left bot_le))
    · let f := E.config j
      have hf := E.config_measurable j
      have hF := (E.config_bound j).trans_lt hB
      have hD := phaseModeDerivative_measurable Q i hf
      have hDPrice := E.spatial_rate hB hW i j
      have hF₀ := (modeSourceNorm_order_mono (Nat.zero_le 20) 1 f).trans_lt hF
      have hD₀ : modeSourceNorm 0 1 (phaseModeDerivative Q i f) < ∞ := by
        rw [← modeSourceNorm_congr_ae hDPrice]
        exact (modeSourceNorm_order_mono (Nat.zero_le 20) 1 _).trans_lt
          ((E.rate_bound _ 1 (Or.inl rfl)).trans_lt hW)
      obtain ⟨hFI,_⟩ := modeSourceNorm_L1_integrable (fun l => (hf l).aestronglyMeasurable) hF₀
      obtain ⟨hDI,_⟩ := modeSourceNorm_L1_integrable (fun l => (hD l).aestronglyMeasurable) hD₀
      change modeSourceNorm 20 q (phaseModeDerivative Q i (localCarrierMode χ f)) ≤ _
      rw [modeSourceNorm_congr_ae (localCarrierMode_modulatedDerivative Q i χ.integrable
        (carrierCutDerivative_integrable β i) hFI hDI)]
      have hq' : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
      refine (modeSourceNorm_add_le 20 hq' _ _).trans
        ((add_le_add (localCarrierMode_L1_left hq (hχD i) hf)
          (localCarrierMode_L1_right hq hχ hD)).trans ?_)
      rw [← mul_add, ← modeSourceNorm_congr_ae hDPrice]
      calc
        _ ≤ normalizedProductConstant 20 * (B*J+J*W) := by
          gcongr
          · exact E.config_bound j
          · exact hχDPrice i hq
          · exact hχPrice (Or.inl rfl)
          · exact E.rate_bound _ q hq
        _ = K*(B+W) := by dsimp only [K]; ring
  · intro θ x hx
    have hx' : x ∈ Metric.ball o β.rIn := hβIn.symm ▸ hx
    have hOne := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx')
    have hRead j : evalMode Q (V j) θ =ᶠ[𝓝 x] evalMode Q (E.config j) θ := by
      filter_upwards [β.eventuallyEq_one_of_mem_ball hx'] with y hy
      change evalMode Q (localCarrierMode χ (E.config j)) θ y = _
      rw [evalMode_localCarrierMode β (E.config_measurable j) ((E.config_bound j).trans_lt hB)]
      simp [hy]
    refine ⟨fun j => ((hRead j).eq_of_nhds).trans (E.config_read θ x j),?_⟩
    rintro ⟨k,j⟩
    refine Fin.cases ?_ (fun i => ?_) k
    · change evalMode Q (localCarrierMode χ (E.rate (0,j))) θ x = _
      rw [evalMode_localCarrierMode β (E.rate_measurable _)
        ((E.rate_bound _ 1 (Or.inl rfl)).trans_lt hW), hOne, E.rate_read]
      simp
    · let f := E.config j
      have hf := E.config_measurable j
      have hF := (E.config_bound j).trans_lt hB
      have hV := (hVPrice j 1 (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top hK hB)
      change evalMode Q (phaseModeDerivative Q i (V j)) θ x = _
      rw [← fderiv_evalMode_apply_axis Q θ x i (hVm j) (phaseFrequencyIntegrable_of_modeNorm (hVm j) hV)
        (phaseFrequency_firstMoment Q (hVm j) ((modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans_lt hV)),
        show _ = fderiv ℝ (evalMode Q f θ) x from ((hRead j).fderiv (𝕜 := ℝ)).eq_of_nhds,
        fderiv_evalMode_apply_axis Q θ x i hf (phaseFrequencyIntegrable_of_modeNorm hf hF)
          (phaseFrequency_firstMoment Q hf ((modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans_lt hF)),
        evalMode_congr_ae Q θ x (fun l => (E.spatial_rate hB hW i j l).symm), E.rate_read]

end QG.Scalar.Geometry.AuxiliaryPrice
