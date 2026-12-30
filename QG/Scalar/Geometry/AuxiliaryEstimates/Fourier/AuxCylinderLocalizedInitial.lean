import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial

/-! A compact extension of the actual priced harmonic initial carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

open private bumpSchwartz fourierScale from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierBump

private theorem carrierBumpFourier_norm_eq {p : Space3} (β : ContDiffBump p)
    (β₀ : ContDiffBump (0 : Space3)) (hIn : β.rIn = β₀.rIn) (hOut : β.rOut = β₀.rOut)
    (k : Space3) : ‖carrierBumpFourier β k‖ = ‖carrierBumpFourier β₀ k‖ := by
  have hb : (bumpSchwartz β : Space3 → ℂ) =
      (bumpSchwartz β₀ : Space3 → ℂ) ∘ (fun x => x + -p) := by
    funext x
    change (β x : ℂ) = (β₀ (x + -p) : ℂ)
    rw [β.apply, β₀.apply, hIn, hOut, sub_zero, sub_eq_add_neg]
  simp only [carrierBumpFourier, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, norm_smul]
  change ‖(auxFourierNormalization : ℂ)‖ *
      ‖𝓕 (bumpSchwartz β : Space3 → ℂ) (fourierScale k)‖ =
    ‖(auxFourierNormalization : ℂ)‖ *
      ‖𝓕 (bumpSchwartz β₀ : Space3 → ℂ) (fourierScale k)‖
  rw [hb]
  change ‖(auxFourierNormalization : ℂ)‖ *
      ‖VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Space3)
        ((bumpSchwartz β₀ : Space3 → ℂ) ∘ (fun x => x + -p)) (fourierScale k)‖ =
    ‖(auxFourierNormalization : ℂ)‖ *
      ‖VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Space3)
        (bumpSchwartz β₀ : Space3 → ℂ) (fourierScale k)‖
  rw [VectorFourier.fourierIntegral_comp_add_right]
  simp only [Circle.norm_smul]

private theorem spatialCutMode_norm_eq {χ ψ : Space3 → ℂ}
    (hχ : Measurable χ) (hψ : Measurable ψ) (h : ∀ k, ‖χ k‖ = ‖ψ k‖)
    (s : ℕ) (q : ℝ≥0∞) :
    modeSourceNorm s q (spatialCutMode χ) = modeSourceNorm s q (spatialCutMode ψ) := by
  rw [spatialCutMode_norm, spatialCutMode_norm]
  refine eLpNorm_congr_norm_ae
    (weightedMode_measurable (spatialCutMode_measurable hχ 0).aestronglyMeasurable)
    (weightedMode_measurable (spatialCutMode_measurable hψ 0).aestronglyMeasurable)
    (.of_forall fun k => ?_)
  simp only [norm_weightedMode, spatialCutMode, ite_true, h k]

private theorem carrierBump_mode_norm_eq {p : Space3} (β : ContDiffBump p)
    (β₀ : ContDiffBump (0 : Space3)) (hIn : β.rIn = β₀.rIn) (hOut : β.rOut = β₀.rOut)
    (s : ℕ) (q : ℝ≥0∞) :
    modeSourceNorm s q (spatialCutMode (carrierBumpFourier β)) =
      modeSourceNorm s q (spatialCutMode (carrierBumpFourier β₀)) :=
  spatialCutMode_norm_eq ((carrierBumpFourier β).continuous.measurable)
    ((carrierBumpFourier β₀).continuous.measurable)
    (carrierBumpFourier_norm_eq β β₀ hIn hOut) s q

private theorem carrierBump_deriv_mode_norm_eq {p : Space3} (β : ContDiffBump p)
    (β₀ : ContDiffBump (0 : Space3)) (hIn : β.rIn = β₀.rIn) (hOut : β.rOut = β₀.rOut)
    (i : Axis) (s : ℕ) (q : ℝ≥0∞) :
    modeSourceNorm s q (spatialCutMode (carrierCutDerivative i (carrierBumpFourier β))) =
      modeSourceNorm s q (spatialCutMode (carrierCutDerivative i (carrierBumpFourier β₀))) := by
  have hm {x : Space3} (b : ContDiffBump x) :
      Measurable (carrierCutDerivative i (carrierBumpFourier b)) := by
    unfold carrierCutDerivative
    have hc := (carrierBumpFourier b).continuous
    fun_prop
  refine spatialCutMode_norm_eq (hm β) (hm β₀) (fun k => ?_) s q
  simp only [carrierCutDerivative, norm_mul, carrierBumpFourier_norm_eq β β₀ hIn hOut k]

private theorem cutoff_norm_lt_top {p : Space3} (β : ContDiffBump p) (s : ℕ) (q : ℝ≥0∞) :
    modeSourceNorm s q (spatialCutMode (carrierBumpFourier β)) < ∞ := by
  rw [spatialCutMode_norm]
  exact (carrierBumpFourier_weighted_memLp β s q).eLpNorm_lt_top

private theorem cutoff_deriv_norm_lt_top {p : Space3} (β : ContDiffBump p) (s : ℕ)
    (q : ℝ≥0∞) (i : Axis) :
    modeSourceNorm s q (spatialCutMode (carrierCutDerivative i (carrierBumpFourier β))) < ∞ := by
  rw [spatialCutMode_norm]
  exact (carrierCutDerivative_weighted_memLp β s q i).eLpNorm_lt_top

private def cutoffBound {p : Space3} (β : ContDiffBump p) : ℝ≥0∞ :=
  let χ := carrierBumpFourier β
  max (modeSourceNorm 45 1 (spatialCutMode χ)) (modeSourceNorm 45 2 (spatialCutMode χ)) +
    ∑ i : Axis, max (modeSourceNorm 45 1 (spatialCutMode (carrierCutDerivative i χ)))
      (modeSourceNorm 45 2 (spatialCutMode (carrierCutDerivative i χ)))

private theorem cutoffBound_lt_top {p : Space3} (β : ContDiffBump p) : cutoffBound β < ∞ := by
  unfold cutoffBound
  exact ENNReal.add_lt_top.mpr ⟨max_lt (cutoff_norm_lt_top β 45 1) (cutoff_norm_lt_top β 45 2),
    ENNReal.sum_lt_top.mpr fun i _ => max_lt (cutoff_deriv_norm_lt_top β 45 1 i)
      (cutoff_deriv_norm_lt_top β 45 2 i)⟩

private theorem cutoff_norm_le {p : Space3} (β : ContDiffBump p) {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2) :
    modeSourceNorm 45 q (spatialCutMode (carrierBumpFourier β)) ≤ cutoffBound β := by
  refine le_trans ?_ le_self_add
  rcases hq with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem cutoff_deriv_norm_le {p : Space3} (β : ContDiffBump p) (i : Axis)
    {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2) :
    modeSourceNorm 45 q (spatialCutMode (carrierCutDerivative i (carrierBumpFourier β))) ≤ cutoffBound β := by
  refine le_trans ?_ (le_add_of_nonneg_left bot_le)
  refine le_trans (b := max (modeSourceNorm 45 1 (spatialCutMode (carrierCutDerivative i (carrierBumpFourier β))))
    (modeSourceNorm 45 2 (spatialCutMode (carrierCutDerivative i (carrierBumpFourier β))))) ?_ ?_
  · rcases hq with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Finset.single_le_sum (f := fun j : Axis => max
      (modeSourceNorm 45 1 (spatialCutMode (carrierCutDerivative j (carrierBumpFourier β))))
      (modeSourceNorm 45 2 (spatialCutMode (carrierCutDerivative j (carrierBumpFourier β)))))
      (fun _ _ => zero_le) (Finset.mem_univ i)

private def cutoffSlowBound {p : Space3} (β : ContDiffBump p) : ℝ≥0∞ :=
  let χ := carrierBumpFourier β
  max ((‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal (3 * (2 : ℝ)^45)) *
      modeSourceNorm 46 1 (spatialCutMode χ))
    (normalizedProductConstant 44 * modeSourceNorm 44 1 (spatialCutMode χ))

private theorem cutoffSlowBound_lt_top {p : Space3} (β : ContDiffBump p) :
    cutoffSlowBound β < ∞ :=
  max_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
    (cutoff_norm_lt_top β 46 1))
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
      (cutoff_norm_lt_top β 44 1))

private theorem carrierBump_reality {p : Space3} (β : ContDiffBump p) :
    ModeConjugateSymmetric (spatialCutMode (carrierBumpFourier β)) :=
  modeConjugateSymmetric_of_real_evalMode 0
    (spatialCutMode_measurable (carrierBumpFourier β).continuous.measurable)
    (cutoff_norm_lt_top β 0 1) fun t x => by rw [evalMode_carrierBump]; exact Complex.conj_ofReal _

private theorem phaseModeDerivative_reality {f : ModeDensity} (hf : ModeConjugateSymmetric f)
    (Q : ℝ) (i : Axis) : ModeConjugateSymmetric (phaseModeDerivative Q i f) := by
  intro l
  filter_upwards [hf l] with k hk
  simp only [phaseModeDerivative, hk, auxModeMultiplier, Complex.star_def, map_mul, Complex.conj_I,
    PiLp.neg_apply, Int.cast_neg, Complex.conj_ofReal]
  push_cast
  ring

theorem localize_cylinderCauchy_uniform_with_profiles {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ C < (∞ : ℝ≥0∞), ∀ (p : Space3) (β : ContDiffBump p),
      β.rIn = rIn → β.rOut = rOut → ∀ (Q : ℝ) (V : ReducedComponent → ModeDensity)
      (G : ReducedRate → ModeDensity) (a b d : ℝ≥0∞),
      a < ∞ → b < ∞ → (∀ j l, Measurable (V j l)) → (∀ k l, Measurable (G k l)) →
      (∀ j, ModeConjugateSymmetric (V j)) → (∀ k, ModeConjugateSymmetric (G k)) →
      (∀ j, modeSourceNorm 45 1 (V j) ≤ a) →
      (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ b) →
      (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) d) →
      (∀ i j l, G (i.succ,j) l =ᵐ[volume] phaseModeDerivative Q i (V j) l) →
      ∃ V' : ReducedComponent → ModeDensity, ∃ G' : ReducedRate → ModeDensity,
        (∀ j l, Measurable (V' j l)) ∧ (∀ k l, Measurable (G' k l)) ∧
        (∀ j, ModeConjugateSymmetric (V' j)) ∧ (∀ k, ModeConjugateSymmetric (G' k)) ∧
        (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V' j) ≤ C * a) ∧
        (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G' k) ≤ C * (a + b)) ∧
        (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G' (0,j)) (C * d)) ∧
        (∀ i j, G' (i.succ,j) = phaseModeDerivative Q i (V' j)) ∧
        (∀ t x, x ∈ Metric.ball p β.rIn →
          (∀ j, evalMode Q (V' j) t x = evalMode Q (V j) t x) ∧
          ∀ k, evalMode Q (G' k) t x = evalMode Q (G k) t x) ∧
        (∀ j, V' j = localCarrierMode (carrierBumpFourier β) (V j)) ∧
        (∀ j, G' (0,j) = localCarrierMode (carrierBumpFourier β) (G (0,j))) := by
  let β₀ : ContDiffBump (0 : Space3) := ⟨rIn, rOut, hIn, hOut⟩
  let C := max (normalizedProductConstant 45 * cutoffBound β₀) (cutoffSlowBound β₀)
  have hA₀ : normalizedProductConstant 45 * cutoffBound β₀ < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
      (cutoffBound_lt_top β₀)
  refine ⟨C, max_lt hA₀ (cutoffSlowBound_lt_top β₀), ?_⟩
  intro p β hβIn hβOut Q V G a b d ha hb hV hG hVr hGr hVb hGb hSlow hComp
  have hCutoff : cutoffBound β = cutoffBound β₀ := by
    simp only [cutoffBound, carrierBump_mode_norm_eq β β₀ hβIn hβOut,
      carrierBump_deriv_mode_norm_eq β β₀ hβIn hβOut]
  have hSlowCutoff : cutoffSlowBound β = cutoffSlowBound β₀ := by
    simp only [cutoffSlowBound, carrierBump_mode_norm_eq β β₀ hβIn hβOut]
  let χ := carrierBumpFourier β
  let A := normalizedProductConstant 45 * cutoffBound β
  have hCA : A ≤ C := by
    dsimp only [A, C]
    rw [hCutoff]
    exact le_max_left _ _
  have hCS : cutoffSlowBound β ≤ C := hSlowCutoff.le.trans (le_max_right _ _)
  let V' (j : ReducedComponent) := localCarrierMode χ (V j)
  let G' (k : ReducedRate) := Fin.cases (motive := fun _ => ModeDensity) (localCarrierMode χ (G (0,k.2)))
    (fun i => phaseModeDerivative Q i (V' k.2)) k.1
  have hχ := χ.continuous.measurable
  have hVm (j l) := localCarrierMode_measurable hχ (hV j) l
  have hVreal (j : ReducedComponent) : ModeConjugateSymmetric (V' j) :=
    normalizedModeProduct_reality (carrierBump_reality β) (hVr j)
  have h₀ (j : ReducedComponent) : G' (0,j) = localCarrierMode χ (G (0,j)) := rfl
  have hSucc (i : Axis) (j : ReducedComponent) : G' (i.succ,j) = phaseModeDerivative Q i (V' j) := rfl
  refine ⟨V', G', hVm, ?_, hVreal, ?_, ?_, ?_, ?_, hSucc, ?_, fun _ => rfl, h₀⟩
  · rintro ⟨i,j⟩ l
    cases i using Fin.cases with
    | zero =>
      rw [h₀]
      exact localCarrierMode_measurable hχ (hG _) l
    | succ k =>
      rw [hSucc]
      exact phaseModeDerivative_measurable Q k (hVm j) l
  · rintro ⟨i,j⟩
    cases i using Fin.cases with
    | zero =>
      rw [h₀]
      exact normalizedModeProduct_reality (carrierBump_reality β) (hGr _)
    | succ k =>
      rw [hSucc]
      exact phaseModeDerivative_reality (hVreal j) Q k
  · intro j q hq
    refine (localCarrierMode_L1_left hq hχ (hV j)).trans ?_
    rw [mul_comm (modeSourceNorm 45 1 (V j)), ← mul_assoc]
    exact mul_le_mul' ((mul_le_mul' le_rfl (cutoff_norm_le β hq)).trans hCA) (hVb j)
  · rintro ⟨i,j⟩ q hq
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [h₀]
      refine (localCarrierMode_L1_right hq hχ (hG _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul' ((mul_le_mul' le_rfl (cutoff_norm_le β (Or.inl rfl))).trans hCA)
        ((hGb _ q hq).trans (le_add_of_nonneg_left bot_le))
    · rw [hSucc]
      refine (localCarrierMode_modulatedDerivative_bound β Q k hq (hV j) ((hVb j).trans_lt ha)).trans ?_
      rw [← modeSourceNorm_congr_ae (hComp k j)]
      calc
        _ ≤ normalizedProductConstant 45 * (a * cutoffBound β + cutoffBound β * b) :=
          mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hVb j) (cutoff_deriv_norm_le β k hq))
            (mul_le_mul' (cutoff_norm_le β (Or.inl rfl)) (hGb _ q hq)))
        _ = A * (a + b) := by dsimp [A]; ring
        _ ≤ C * (a + b) := mul_le_mul' hCA le_rfl
  · intro j q hq
    rw [h₀, carrierSlowBound_iff]
    obtain ⟨hd, hm⟩ := carrierSlowBound_iff.mp ((hSlow j q hq).localCarrierMode β hq (hG _))
    have hle : cutoffSlowBound β * d ≤ C * d := mul_le_mul' hCS le_rfl
    exact ⟨hd.trans hle, hm.trans hle⟩
  · intro t x hx
    have hOne := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    have hv (j : ReducedComponent) := (hVb j).trans_lt ha
    constructor
    · intro j
      simp [V', χ, evalMode_localCarrierMode β (hV j) (hv j) Q t x, hOne]
    · rintro ⟨i,j⟩
      refine Fin.cases ?_ (fun k => ?_) i
      · rw [h₀]
        rw [evalMode_localCarrierMode β (hG _) ((hGb _ 1 (Or.inl rfl)).trans_lt hb) Q t x, hOne]
        simp
      · rw [hSucc]
        exact (evalMode_localCarrierMode_modulatedDerivative_eq β (hV j) (hv j) Q t k hx).trans
          (evalMode_congr_ae Q t x (fun l => (hComp k j l).symm))

theorem localize_cylinderCauchy_uniform {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ C < (∞ : ℝ≥0∞), ∀ (p : Space3) (β : ContDiffBump p),
      β.rIn = rIn → β.rOut = rOut → ∀ (Q : ℝ) (V : ReducedComponent → ModeDensity)
      (G : ReducedRate → ModeDensity) (a b d : ℝ≥0∞),
      a < ∞ → b < ∞ → (∀ j l, Measurable (V j l)) → (∀ k l, Measurable (G k l)) →
      (∀ j, ModeConjugateSymmetric (V j)) → (∀ k, ModeConjugateSymmetric (G k)) →
      (∀ j, modeSourceNorm 45 1 (V j) ≤ a) →
      (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ b) →
      (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) d) →
      (∀ i j l, G (i.succ,j) l =ᵐ[volume] phaseModeDerivative Q i (V j) l) →
      ∃ V' : ReducedComponent → ModeDensity, ∃ G' : ReducedRate → ModeDensity,
        (∀ j l, Measurable (V' j l)) ∧ (∀ k l, Measurable (G' k l)) ∧
        (∀ j, ModeConjugateSymmetric (V' j)) ∧ (∀ k, ModeConjugateSymmetric (G' k)) ∧
        (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V' j) ≤ C * a) ∧
        (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G' k) ≤ C * (a + b)) ∧
        (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G' (0,j)) (C * d)) ∧
        (∀ i j, G' (i.succ,j) = phaseModeDerivative Q i (V' j)) ∧
        (∀ t x, x ∈ Metric.ball p β.rIn →
          (∀ j, evalMode Q (V' j) t x = evalMode Q (V j) t x) ∧
          ∀ k, evalMode Q (G' k) t x = evalMode Q (G k) t x) := by
  obtain ⟨C, hC, hLocal⟩ := localize_cylinderCauchy_uniform_with_profiles hIn hOut
  refine ⟨C, hC, ?_⟩
  intro p β hBi hBo Q V G a b d ha hb hV hG hVr hGr hVb hGb hSlow hComp
  obtain ⟨V', G', hVm, hGm, hVreal, hGreal, hVn, hGn, hGs, hDeriv, hRead, _, _⟩ :=
    hLocal p β hBi hBo Q V G a b d ha hb hV hG hVr hGr hVb hGb hSlow hComp
  exact ⟨V', G', hVm, hGm, hVreal, hGreal, hVn, hGn, hGs, hDeriv, hRead⟩

/-- The artificial Cauchy extension agrees with the original Cauchy slice
on the whole inner chart and obeys configuration, rate and slow rate
prices in the weighted Fourier norms. Its gradients are defined by the
physical shifted multipliers at every Fourier mode. -/
theorem localize_cylinderCauchy {p : Space3} (β : ContDiffBump p) :
    ∃ C < (∞ : ℝ≥0∞), ∀ (Q : ℝ) (V : ReducedComponent → ModeDensity)
      (G : ReducedRate → ModeDensity) (a b d : ℝ≥0∞),
      a < ∞ → b < ∞ → (∀ j l, Measurable (V j l)) → (∀ k l, Measurable (G k l)) →
      (∀ j, ModeConjugateSymmetric (V j)) → (∀ k, ModeConjugateSymmetric (G k)) →
      (∀ j, modeSourceNorm 45 1 (V j) ≤ a) →
      (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ b) →
      (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) d) →
      (∀ i j l, G (i.succ,j) l =ᵐ[volume] phaseModeDerivative Q i (V j) l) →
      ∃ V' : ReducedComponent → ModeDensity, ∃ G' : ReducedRate → ModeDensity,
        (∀ j l, Measurable (V' j l)) ∧ (∀ k l, Measurable (G' k l)) ∧
        (∀ j, ModeConjugateSymmetric (V' j)) ∧ (∀ k, ModeConjugateSymmetric (G' k)) ∧
        (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V' j) ≤ C * a) ∧
        (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G' k) ≤ C * (a + b)) ∧
        (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G' (0,j)) (C * d)) ∧
        (∀ i j, G' (i.succ,j) = phaseModeDerivative Q i (V' j)) ∧
        (∀ t x, x ∈ Metric.ball p β.rIn →
          (∀ j, evalMode Q (V' j) t x = evalMode Q (V j) t x) ∧
          ∀ k, evalMode Q (G' k) t x = evalMode Q (G k) t x) := by
  obtain ⟨C, hC, h⟩ := localize_cylinderCauchy_uniform β.rIn_pos β.rIn_lt_rOut
  exact ⟨C, hC, h p β rfl rfl⟩

end QG.Scalar.Geometry.AuxiliaryPrice
