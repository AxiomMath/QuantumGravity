import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConfiguration
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSignedEnergyBudget

/-! Fixed-scale continuation on either sign propagates a finite
ordinary rate bound to the same original cutoff limit. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Scalar.Geometry.Dirichlet (volterra_bound_signed)

set_option maxHeartbeats 1700000 in
/-- A linear high-energy row and the exact configuration equation
give a finite order price on the original closed signed cutoff limit.
The entrance and row constants can vary with the order and the
chosen carrier. -/
theorem carrierReachedHigherRate_bound_of_fixed_scale_rows {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s m : ℕ)
    (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    {ρ T D C : ℝ} (hρ : 0 < ρ) (hρT : ρ < T) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (u : ℕ → ℝ → CylinderReducedState) (v : ℝ → CylinderReducedState)
    (B : ℕ → ℝ → Index → Index → CylinderL1) :
    let I := Ioo (-T) T
    let E n t := Real.sqrt (carrierSymmetricEnergySq 1 m n (B n t) (fun k => u n t (.inr k)))
    let H n t := carrierReachedConfigurationHigh 1 m n (u n t)
    TendstoUniformlyOn u v atTop (Icc (-ρ) ρ) →
    (∀ᶠ n in atTop,
      (∀ j, u n 0 (.inl j) = 0) ∧
      (∀ t ∈ I, HasDerivAt (u n) (cylinderCompressedField P M s n Q a (u n t)) t) ∧
      ContinuousOn (E n) I ∧
      (∀ t ∈ I, (∑ b, ∑ k, ‖B n t b k‖) ≤ 1/2) ∧
      (∀ t ∈ I, ∀ k : ReducedRate, cylinderCut n (u n t (.inr k)) = u n t (.inr k)) ∧
      (∀ t ∈ I, E n t ≤ D + C * ∫ x in Ι 0 t, (E n x + H n x))) →
    ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
      eLpNorm (cylinderWeightedMode m (fun l ξ => v t (.inr k) (l,ξ))) 2
        phaseFrequencyMeasure ≤ ENNReal.ofReal (2 * (D * Real.exp ((C+2)*ρ))) := by
  intro I E H hLimit hRows
  have hT : 0 < T := hρ.trans hρT
  have hClosed : Icc (-ρ) ρ ⊆ I := fun _ ht => abs_lt.mp ((abs_le.mpr ht).trans_lt hρT)
  have hRows' : ∀ᶠ n in atTop, ∀ t ∈ Icc (-ρ) ρ,
      (∀ k : ReducedRate, cylinderCut n (u n t (.inr k)) = u n t (.inr k)) ∧
      (∑ b, ∑ k, ‖B n t b k‖) ≤ 1/2 ∧ E n t ≤ D * Real.exp ((C+2)*ρ) := by
    filter_upwards [hRows] with n hn
    obtain ⟨hInitial,hFlow,hEc,hB,hCut,hEnergy⟩ := hn
    have hContinuous : ContinuousOn (H n) I :=
      (continuous_carrierReachedConfigurationHigh 1 m n).comp_continuousOn
        (fun x hx => (hFlow x hx).continuousAt.continuousWithinAt)
    have hH := carrierReachedConfigurationHigh_le_integral_energy P M s m n 1 Q a hT (u n)
      hFlow hInitial (B n) hB hEc
    let U (t : ℝ) := E n t + H n t
    have hU (x : ℝ) : 0 ≤ U x := add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hBound (t : ℝ) (ht : t ∈ I) : U t ≤ D + (C+2)*|∫ x in 0..t, U x| := by
      have hSub : uIcc 0 t ⊆ I := ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr hT,hT⟩ ht
      have hInt := setIntegral_mono_on (μ := volume)
        ((hEc.mono hSub).integrableOn_compact isCompact_uIcc |>.mono_set uIoc_subset_uIcc)
        (((hEc.add hContinuous).mono hSub).integrableOn_compact isCompact_uIcc |>.mono_set uIoc_subset_uIcc)
        measurableSet_uIoc (fun x _ => le_add_of_nonneg_right (show 0 ≤ H n x from norm_nonneg _))
      change (∫ x in Ι 0 t, E n x) ≤ (∫ x in Ι 0 t, E n x + H n x) at hInt
      have h2 := mul_le_mul_of_nonneg_left hInt (by norm_num : (0 : ℝ) ≤ 2)
      have hE := hEnergy t ht
      have hConfig : H n t ≤ 2 * ∫ x in Ι 0 t, E n x := hH t ht
      rw [intervalIntegral.abs_intervalIntegral_eq,abs_of_nonneg (setIntegral_nonneg measurableSet_uIoc
        (fun x _ => hU x))]
      change _ ≤ D + (C+2) * ∫ x in Ι 0 t, (E n x + H n x)
      dsimp only [U]
      linarith only [hE,hConfig,h2]
    intro t ht
    have ht' := hClosed ht
    have hVolterra := volterra_bound_signed hD (by positivity : 0 ≤ C+2)
      (fun x _ => hU x) (hEc.add hContinuous) hBound (abs_lt.mpr ht')
    refine ⟨hCut t ht',hB t ht',?_⟩
    refine (le_add_of_nonneg_right (show 0 ≤ H n t from norm_nonneg _)).trans
      (hVolterra.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD))
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)
  intro t ht k
  have h := carrierReachedHigherRate_bound_of_uniform hLimit 1 m B hRows' t ht k
  have he (f : ModeDensity) : cylinderRescaledMode 1 m f = cylinderWeightedMode m f := by
    funext p
    simp only [cylinderWeightedMode,cylinderRescaledMode,one_pow,one_mul]
  rwa [he] at h

end QG.Scalar.Geometry.AuxiliaryPrice
