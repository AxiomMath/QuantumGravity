import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleEnergyProfile
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleClosedLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenReachedEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierFullMatrix

/-! The exact fixed-scale forcing gives arbitrary Sobolev persistence on
the same closed signed comparison, with a single low Taylor radius. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

theorem exists_carrierFixedScale_signed_rate_price {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (hs : 0 < s) :
    ∃ δ > 0, ∀ (m : ℕ) (_hm : 0 < m) (Q : ℝ) (_hQ : 1 ≤ Q)
      (L Lₜ H₀ V₀ : ℝ), 0 ≤ L → 0 ≤ Lₜ → 0 ≤ H₀ → 0 ≤ V₀ →
      ∀ (a : ReducedComponent → HarmonicLp 1)
        (u : ℕ → ℝ → CylinderReducedState) (v : ℝ → CylinderReducedState)
        (ρ : ℝ), 0 < ρ →
    let A n t := configurationSources s n a (u n t)
    let C n t := cylinderUndividedCoefficient P M s (A n t)
    let B n t := cylinderUndividedTimeTail P M s (A n t)
    let vel n t := cylinderCompressedField P M s n Q a (u n t)
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, carrierRescaledNorm 1 m (sourceDensity s (a j)) ≤ ENNReal.ofReal H₀) →
    TendstoUniformlyOn u v atTop (Icc (-ρ) ρ) →
    (∀ᶠ n in atTop, (∀ j, u n 0 (.inl j) = 0) ∧
      (∀ k : ReducedRate, carrierRescaledNorm 1 m (fun l ξ => cylinderCut n (u n 0 (.inr k)) (l,ξ)) ≤ ENNReal.ofReal V₀) ∧
      ∀ t ∈ Icc (-ρ) ρ, HasDerivAt (u n) (vel n t) t ∧
        (u n t).FourierReal ∧ P.Fits s (A n t) ∧ M.Fits s (A n t) ∧
        (∀ θ x k, reachedConfigurationReadout s n Q θ x a (u n t) ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
        (∀ θ x, reachedConfigurationReadout s n Q θ x a (u n t) ∈ eball (0 : ReducedComponent → ℝ) M.radius) ∧
        ‖cylinderMassSource M s (A n t)‖ ≤ 1/4 ∧ (∑ b, ∑ k, ‖B n t b k‖) ≤ 1/2 ∧
        (∀ θ x, (reducedInverse (reachedConfigurationReadout s n Q θ x a (u n t))).IsSymm) ∧
        (∀ b, cylinderCut n (u n t b) = u n t b) ∧
        ‖A n t‖ < δ ∧
        (∀ k, eLpNorm (carrierRootMode 1 1 (u n t (.inr k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
        (∀ k, ‖C n t k‖ₑ ≤ ENNReal.ofReal L) ∧
        (∀ k, eLpNorm (carrierRootMode 1 1 (C n t k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
        (∀ j, carrierRescaledNorm 1 (2*m+6) (sourceDensity s (A n t j)) < ∞) ∧
        (∀ k : ReducedRate, eLpNorm (vel n t (.inr k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L)) →
    (∀ᶠ n in atTop, ∀ t ∈ Ioo (-ρ) ρ,
      (∀ k θ x, ∃ d : ℝ, HasDerivAt (fun τ => (cylinderL1Readout Q θ x (C n τ k)).re) d t ∧ ‖d‖ ≤ Lₜ) ∧
      (∀ i k θ x, ∃ d : ℝ, HasLineDerivAt ℝ
        (fun y => (cylinderL1Readout Q θ y (C n t (some (.inl (i,k))))).re) d x (axis i) ∧ ‖d‖ ≤ Lₜ)) →
    ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
      eLpNorm (cylinderWeightedMode m (fun l ξ => v t (.inr k) (l,ξ))) 2 phaseFrequencyMeasure ≤ H := by
  classical
  obtain ⟨δ,hδ,hForcing⟩ := exists_carrierFixedScale_energy_forcing_of_profile P M s
  refine ⟨δ,hδ,?_⟩
  intro m hm Q hQ L Lₜ H₀ V₀ hL hLₜ hH₀ hV₀ a u v ρ hρ A C B vel ha haH hConv hRows hMul
  have hu : ∀ᶠ n in atTop, ContinuousOn (u n) (Icc (-ρ) ρ) :=
    hRows.mono fun _ hn t ht => (hn.2.2 t ht).1.continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc (-ρ) ρ) := hConv.continuousOn hu.frequently
  obtain ⟨K,hK,hF⟩ := hForcing m hm Q L hL
  let I := Ioo (-ρ) ρ
  let E n t := Real.sqrt (carrierSymmetricEnergySq 1 m n (B n t) (fun k => u n t (.inr k)))
  let H n t := carrierReachedConfigurationHigh 1 m n (u n t)
  let p := (1+(Fintype.card Axis : ℝ)) * (‖auxFourierNormalization‖⁻¹ * Lₜ)
  let J₀ := (Fintype.card ReducedComponent : ℝ)
  let I₀ := (Fintype.card Index : ℝ)
  let D := (J₀ * Fintype.card (Fin (2*m) → Option Index)) * (2*p*I₀^2+2*I₀*K)
  let C₀ := Real.sqrt ((3/2 : ℝ)*J₀*I₀)*V₀ + D*(Q*H₀*ρ)
  let C₁ := D*(1+Q)
  have hD : 0 ≤ D := by dsimp [D,p,J₀,I₀]; positivity
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨ENNReal.ofReal (2*(C₀*Real.exp ((C₁+2)*ρ))),ENNReal.ofReal_lt_top,?_⟩
  apply carrierReachedHigherRate_bound_of_fixed_scale_closed_rows P M s m Q a hρ hC₀ hC₁ u v B hConv hv
  filter_upwards [hRows,hMul] with n hn hmₙ
  obtain ⟨hInit,hV,hOn⟩ := hn
  have hOn' (t : ℝ) (ht : t ∈ I) := hOn t (Ioo_subset_Icc_self ht)
  have hFlow t (ht : t ∈ I) := (hOn' t ht).1
  have hChart (t : ℝ) (ht : t ∈ I) :
      (u n t).FourierReal ∧ P.Fits s (A n t) ∧ M.Fits s (A n t) ∧
      (∀ θ x k, reachedConfigurationReadout s n Q θ x a (u n t) ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      (∀ θ x, reachedConfigurationReadout s n Q θ x a (u n t) ∈ eball (0 : ReducedComponent → ℝ) M.radius) ∧
      ‖cylinderMassSource M s (A n t)‖ < 1 ∧ (∑ b, ∑ k, ‖B n t b k‖) ≤ 1/2 ∧
      (∀ θ x, (reducedInverse (reachedConfigurationReadout s n Q θ x a (u n t))).IsSymm) := by
    obtain ⟨_,hReal,hP,hM,hPball,hMball,hMass,hB,hSym,_⟩ := hOn' t ht
    exact ⟨hReal,hP,hM,hPball,hMball,hMass.trans_lt (by norm_num),hB,hSym⟩
  obtain ⟨hE,hBound⟩ := carrierReachedEnergy_signed_le_of_frozen_forcing_at_order P M hs m n 1 Q a (u n)
    (μ := 1) (r := ρ) (B₀ := V₀) (L := Lₜ) (K := K) (H₀ := H₀)
    zero_le_one hQ₀ hρ hV₀ hLₜ hK hH₀ ha (fun t ht => hasDerivAt_pi.mp (hFlow t ht))
    (fun k => by simpa only [mul_one] using hV k) hChart hmₙ (by
      intro t ht j I b
      obtain ⟨_,_,_,_,_,_,hMass,hB,_,hCut,hNear,hLow,hCnorm,hCweighted,hReg,hVel⟩ := hOn' t ht
      have h := hF n a (u n t) j H₀ hH₀ hNear hCut hLow hCnorm hCweighted haH hReg hMass hB
        (fun b => hVel (b,j)) I b
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
      have hEt : 0 ≤ E n t := Real.sqrt_nonneg _
      have hHt : 0 ≤ H₀ + H n t := add_nonneg hH₀ (norm_nonneg _)
      change E n t + (H₀+H n t) ≤ (1+Q*1^2)*E n t+Q*1*(H₀+H n t)
      simp only [one_pow,mul_one]
      exact add_le_add (le_mul_of_one_le_left hEt (by linarith)) (le_mul_of_one_le_left hHt hQ))
  have hH : ContinuousOn (H n) I :=
    (continuous_carrierReachedConfigurationHigh 1 m n).comp_continuousOn
      (fun t ht => (hFlow t ht).continuousAt.continuousWithinAt)
  refine ⟨hInit,hFlow,hE,fun t ht => (hChart t ht).2.2.2.2.2.2.1,
    fun t ht k => ?_,fun t ht => ?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,hCut,_⟩ := hOn' t ht
    exact hCut (.inr k)
  · have hh := hBound t ht
    simp only [one_pow,mul_one] at hh
    have hSub : uIcc 0 t ⊆ I := ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr hρ,hρ⟩ ht
    have hIntegrable (f : ℝ → ℝ) (hf : ContinuousOn f I) :
        IntegrableOn f (Ι 0 t) :=
      ((hf.mono hSub).integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc
    have hSum : IntegrableOn (fun x => E n x + H n x) (Ι 0 t) :=
      hIntegrable _ (hE.add hH)
    have hConstant : IntegrableOn (fun _ : ℝ => Q*H₀) (Ι 0 t) :=
      hIntegrable _ continuousOn_const
    have hInt :
        (∫ x in Ι 0 t, (1+Q)*E n x + Q*(H₀+H n x)) ≤
          (∫ x in Ι 0 t, (1+Q)*(E n x+H n x) + Q*H₀) := by
      refine setIntegral_mono_on
        (hIntegrable _ ((continuousOn_const.mul hE).add
          (continuousOn_const.mul (continuousOn_const.add hH))))
        ((hSum.const_mul _).add hConstant) measurableSet_uIoc (fun x _ => ?_)
      have hHx : 0 ≤ H n x := norm_nonneg _
      nlinarith only [hHx]
    have hSplit :
        (∫ x in Ι 0 t, (1+Q)*(E n x+H n x) + Q*H₀) =
          (1+Q)*(∫ x in Ι 0 t, E n x+H n x) + (∫ _ in Ι 0 t, Q*H₀) := by
      calc
        _ = (∫ x in Ι 0 t, (1+Q)*(E n x+H n x)) + (∫ _ in Ι 0 t, Q*H₀) :=
          integral_add (hSum.const_mul _) hConstant
        _ = _ := by rw [integral_const_mul]
    have hLen : (∫ _ in Ι 0 t, Q*H₀) ≤ Q*H₀*ρ := by
      rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_uIoc,sub_zero,
        ENNReal.toReal_ofReal (abs_nonneg t),mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (mul_nonneg hQ₀ hH₀)
    change E n t ≤ Real.sqrt ((3/2 : ℝ)*J₀*I₀)*V₀ +
      D*(∫ x in Ι 0 t, (1+Q)*E n x + Q*(H₀+H n x)) at hh
    refine hh.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hInt.trans (hSplit.le.trans (add_le_add le_rfl hLen))) hD)).trans_eq ?_)
    dsimp only [C₀,C₁]
    ring

end QG.Scalar.Geometry.AuxiliaryPrice
