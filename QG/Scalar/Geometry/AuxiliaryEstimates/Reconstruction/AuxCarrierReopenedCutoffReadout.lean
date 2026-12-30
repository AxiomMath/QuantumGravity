import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedReducedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformEntrancePrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedCutoffComparison

/-! Uniform cutoff errors in the value and angular trace of the changed rates. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutoff_inv_tendsto_zero from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedCutoffComparison
open private evalMode_sub_of_norm from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferWeakReopen
open private cutDensity_measurable cutPrice_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private cylinderWeightedMode_measurable_of_pair from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutReadoutTail
open private eLpNorm_weightedCylinder_mono from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

set_option maxHeartbeats 4000000 in
private theorem exists_evalMode_cylinderEnvelope_cut_sub_le :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ {m : ℕ} (I : Fin m → Index) (J : Finset (Fin m))
      (_hJ : J.card ≤ 1) (n : ℕ) (f : CylinderL2) {W : ℝ≥0∞}, W < ∞ →
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤ W →
      ∀ θ x,
      ‖evalMode 0 (fun l ξ => cylinderEnvelopeJet I J (⇑(cylinderCut n f)) (l,ξ)) θ x -
        evalMode 0 (fun l ξ => cylinderEnvelopeJet I J (⇑f) (l,ξ)) θ x‖ₑ ≤
        K * ENNReal.ofReal ((1 + (n : ℝ)^2)⁻¹) * W := by
  obtain ⟨K,hK,hTail⟩ := exists_evalMode_cylinderCut_jet_tail_bound
  obtain ⟨D,hD,hPrice⟩ := exists_developedSource_cylinderL2_constant
  refine ⟨K,hK,?_⟩
  intro m I J hJ n f W hW hWN θ x
  let U (v : CylinderL2) : ModeDensity := fun l ξ => cylinderEnvelopeJet I J (⇑v) (l,ξ)
  have hMeas (v : CylinderL2) (l : ℤ) : Measurable (U v l) :=
    (cylinderEnvelopeJet_measurable I J (Lp.stronglyMeasurable v).measurable).comp
      (measurable_const.prodMk measurable_id)
  have hWeighted (v : CylinderL2) : eLpNorm (cylinderWeightedMode 2 (U v)) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderWeightedMode 3 (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure := by
    have hm := measurable_from_prod_countable_right (fun l => hMeas v l)
    apply eLpNorm_mono ((cylinderWeightedMode_measurable_of_pair 2 hm).aestronglyMeasurable)
    intro p
    let A : ℝ := 1 + (p.1 : ℝ)^2 + ‖p.2‖^2
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have h := norm_cylinderEnvelopeJet_le I J (hJ.trans (by decide : 1 ≤ 2*1)) (⇑v) p
    change ‖((A^2 : ℝ) : ℂ) * cylinderEnvelopeJet I J (⇑v) p‖ ≤ ‖((A^3 : ℝ) : ℂ) * v p‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hA 2),
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hA 3)]
    rw [show A^3 * ‖v p‖ = A^2 * (A * ‖v p‖) by ring]
    exact mul_le_mul_of_nonneg_left (by simpa only [cylinderWeightedMode, pow_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hA, A] using h) (pow_nonneg hA 2)
  have hFin (v : CylinderL2) (hv : eLpNorm (cylinderWeightedMode 3 (fun l ξ => v (l,ξ)))
      2 phaseFrequencyMeasure < ∞) : modeSourceNorm 0 1 (U v) < ∞ :=
    (le_max_left _ _).trans_lt ((hPrice 0 (hMeas v)).trans_lt
      (ENNReal.mul_lt_top hD ((hWeighted v).trans_lt hv)))
  have hF := hFin f ((eLpNorm_weightedCylinder_mono 3 4 (by decide) f).trans_lt (hWN.trans_lt hW))
  have hCut : eLpNorm (cylinderWeightedMode 3 (fun l ξ => cylinderCut n f (l,ξ))) 2 phaseFrequencyMeasure < ∞ := by
    have h := carrierRescaledNorm_cut_le 1 3 n f
    change eLpNorm (cylinderRescaledMode 1 3 (fun l ξ => cylinderCut n f (l,ξ))) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderRescaledMode 1 3 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure at h
    have he (g : CylinderL2) : cylinderRescaledMode 1 3 (fun l ξ => g (l,ξ)) =
            cylinderWeightedMode 3 (fun l ξ => g (l,ξ)) := by
          funext p
          simp [cylinderRescaledMode,cylinderWeightedMode]
    rw [he,he] at h
    exact h.trans_lt ((eLpNorm_weightedCylinder_mono 3 4 (by decide) f).trans_lt (hWN.trans_lt hW))
  have hSub l : U (cylinderCut n f - f) l =ᵐ[volume] (U (cylinderCut n f) - U f) l := by
    filter_upwards [cylinder_ae_section (Lp.coeFn_sub (cylinderCut n f) f) l] with ξ hξ
    simp only [U,cylinderEnvelopeJet,hξ,Pi.sub_apply,mul_sub]
  have hEval : evalMode 0 (U (cylinderCut n f - f)) θ x =
      evalMode 0 (U (cylinderCut n f)) θ x - evalMode 0 (U f) θ x := by
    rw [evalMode_congr_ae 0 θ x hSub]
    exact evalMode_sub_of_norm x (hMeas _) (hMeas _) (hFin _ hCut) hF
  rw [← hEval]
  simpa only [pow_one] using (hTail I J 1 1 n (hJ.trans (by decide)) f 0 θ x).trans
    (mul_le_mul_right hWN _)

set_option maxHeartbeats 4000000 in
/-- A single eventual cutoff threshold works for all velocities with the
same ordinary cylindrical order-eight bound. The pointwise phase and
value prices are read from the uncut entrance. -/
theorem eventually_reopened_cutoff_value_and_longitudinal_of_phase
    {Q μ A W : ℝ} (hQ : 1 ≤ Q) (hμ : 0 < μ) (_hA : 0 ≤ A) (_hW : 0 ≤ W) :
    ∀ᶠ n : ℕ in atTop, ∀ f : CylinderL2,
    let g : ModeDensity := fun l ξ => f (l,ξ)
    eLpNorm (cylinderWeightedMode 4 g) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal W →
    (∀ θ x, |(evalMode 0 g θ x).re| ≤ A*μ ∧
      |(evalMode 0 (angularModeDerivative g) θ x).re| ≤ A*μ) →
    ∀ θ x, |(cylinderCutReadout n 0 θ x f).re| ≤ (A+1)*μ ∧
      |(cylinderCutReadout n 0 θ x
        (cylinderCutDerivative Q n 2 f)).re| ≤ (A+1)*Q*μ +
        |(cylinderCutReadout n 0 θ x (cylinderCutDerivative 0 n 2 f)).re| := by
  obtain ⟨K,hK,hTail⟩ := exists_evalMode_cylinderEnvelope_cut_sub_le
  let R := K * ENNReal.ofReal W
  have hR : R < ∞ := ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top
  have hT : Tendsto (fun n : ℕ => R.toReal * (1 + (n : ℝ)^2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using cutoff_inv_tendsto_zero.const_mul R.toReal
  filter_upwards [hT.eventually_le_const hμ] with n hn
  intro f g hf hSharp θ x
  let F : ModeDensity := fun l ξ => cylinderCut n f (l,ξ)
  have hB : K * ENNReal.ofReal ((1+(n:ℝ)^2)⁻¹) * ENNReal.ofReal W ≤ ENNReal.ofReal μ := by
    rw [mul_right_comm K _ (ENNReal.ofReal W), ← show R = K * ENNReal.ofReal W from rfl,
      ← ENNReal.ofReal_toReal hR.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hn
  have hReal {z w : ℂ} (h : ‖z-w‖ₑ ≤ ENNReal.ofReal μ) : |z.re - w.re| ≤ μ := by
    refine (Complex.abs_re_le_norm (z-w)).trans ?_
    exact (ENNReal.ofReal_le_ofReal_iff hμ.le).mp (by simpa only [ofReal_norm] using h)
  have hVal : |(evalMode 0 F θ x).re - (evalMode 0 g θ x).re| ≤ μ := by
    apply hReal
    simpa [cylinderEnvelopeJet,F,g] using
      (hTail (fun _ : Fin 0 => (0 : Index)) ∅ (by simp) n f ENNReal.ofReal_lt_top hf θ x).trans hB
  have hAng : |(evalMode 0 (angularModeDerivative F) θ x).re -
      (evalMode 0 (angularModeDerivative g) θ x).re| ≤ μ := by
    change |(evalMode 0 (fun l ξ => (Complex.I * (l : ℂ)) * F l ξ) θ x).re -
      (evalMode 0 (fun l ξ => (Complex.I * (l : ℂ)) * g l ξ) θ x).re| ≤ μ
    apply hReal
    simpa [cylinderEnvelopeJet,cylinderEnvelopeSymbol,F,g] using
      (hTail (fun _ : Fin 1 => (0 : Index)) Finset.univ (by simp) n f ENNReal.ofReal_lt_top hf θ x).trans hB
  have hSmall {a b : ℝ} (h₀ : |b| ≤ A*μ) (h₁ : |a-b| ≤ μ) : |a| ≤ (A+1)*μ := by
    calc
      |a| = |(a-b)+b| := by rw [sub_add_cancel]
      _ ≤ |a-b|+|b| := abs_add_le _ _
      _ ≤ μ+A*μ := add_le_add h₁ h₀
      _ = _ := by ring
  refine ⟨?_,?_⟩
  · rw [cylinderCutReadout_apply]
    exact hSmall (hSharp θ x).1 hVal
  · rw [cylinderCutReadout_cutDerivative, cylinderCutReadout_cutDerivative]
    change |(evalMode 0 (phaseModeDerivative Q 2 F) θ x).re| ≤
      (A+1)*Q*μ + |(evalMode 0 (phaseModeDerivative 0 2 F) θ x).re|
    rw [evalMode_liftedDerivative_unshifted_eq (f := F)
      (cutDensity_measurable n f) (cutPrice_finite 1 n f).1]
    simp only [ite_true,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hQ), add_comm,
      show (A+1)*Q*μ = Q*((A+1)*μ) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (hSmall (hSharp θ x).2 hAng) (zero_le_one.trans hQ)) le_rfl

set_option maxHeartbeats 3000000 in
/-- A common cutoff threshold preserves the sharp value and longitudinal
rates, while the ordinary derivative retains its Fourier entrance loss. -/
theorem exists_eventually_reopened_cutoff_entry_rates {A W β : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hβ : β < 1) :
    ∃ G K : ℝ, 0 ≤ G ∧ 0 ≤ K ∧
      ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q →
      let μ := weakScale S
      ∀ᶠ n : ℕ in atTop, ∀ f : CylinderL2,
        let g : ModeDensity := fun l ξ => f (l,ξ)
        modeSourceNorm 1 1 g ≤ ENNReal.ofReal (W*S^β*μ) →
        eLpNorm (cylinderWeightedMode 4 g) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal W →
        (∀ θ x, |(evalMode 0 g θ x).re| ≤ A*μ ∧
          |(evalMode 0 (angularModeDerivative g) θ x).re| ≤ A*μ) →
        ∀ p : Space3 × ℝ,
          (|(cylinderCutReadout n 0 p.2 p.1 f).re| ≤ G*μ ∧
            |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 f)).re| ≤ G*Q*μ) ∧
          ∀ i : Axis,
            |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i f)).re| ≤ K*S^β*μ := by
  obtain ⟨D,hD,hOrd⟩ := exists_cylinderCutReadout_lowSpatialRatePrices_of_entrance
  let K := D*W
  let G := (A+1)+K
  have hK : 0 ≤ K := mul_nonneg hD hW
  refine ⟨G,K,by dsimp only [G]; positivity,hK,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with S hS
  intro Q hSQ μ
  have hQ : 1 ≤ Q := hS.le.trans hSQ
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hPow : S^β ≤ Q := (by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hS.le hβ.le : S^β ≤ S).trans hSQ
  have hPrice : 0 ≤ W*S^β*μ := by positivity
  filter_upwards [eventually_reopened_cutoff_value_and_longitudinal_of_phase hQ hμ hA hW]
    with n hn
  intro f g hLow hHigh hSharp p
  obtain ⟨hVal,hLong⟩ := hn f hHigh hSharp p.2 p.1
  have hSpatial i := (hOrd Q hQ n f g hPrice EventuallyEq.rfl hLow p).2.1 i
  have hG : A+1 ≤ G := le_add_of_nonneg_right hK
  refine ⟨⟨hVal.trans (mul_le_mul_of_nonneg_right hG hμ.le), ?_⟩,
    fun i => (hSpatial i).trans_eq (by dsimp only [K]; ring)⟩
  calc
    _ ≤ (A+1)*Q*μ + D*(W*S^β*μ) := hLong.trans (add_le_add le_rfl (hSpatial 2))
    _ ≤ (A+1)*Q*μ + K*Q*μ := by
      apply add_le_add le_rfl
      calc
        _ = K*S^β*μ := by dsimp only [K]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hK) hμ.le
    _ = _ := by dsimp only [G]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
