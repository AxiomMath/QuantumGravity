import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierCompressedMeanRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierLongitudinalBudget

/-! Signed physical phase means on exactly the tenth-order carrier
bootstrap, and the simultaneous spatial-rate and phase-mean closure. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private norm_carrierCutMeanReadout_le_uniform from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanBudget

/-- The actual phase mean of each projected rate satisfies the signed
mean inequality from the tenth-order Fourier caps and the physical
unprojected forcing majorant. The cutoff is uniform over all reached
times, points and fitted data at fixed carrier and envelope scales. -/
theorem eventually_carrierCompressed_phaseMean_rates_of_orderTen_le
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (Q : ℝ)
    {H E : ℝ≥0∞} (hH : H < ∞) (hE : E < ∞) {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (j : ReducedComponent) (z₀ v₀ : CylinderL2) (A V : ModeDensity)
      {C₀ C₁ : ℝ≥0∞}, C₀ < ∞ → C₁ < ∞ →
      (⇑z₀ =ᵐ[phaseFrequencyMeasure] fun p => A p.1 p.2) →
      (⇑v₀ =ᵐ[phaseFrequencyMeasure] fun p => V p.1 p.2) →
      modeSourceNorm 45 1 A ≤ C₀ * ENNReal.ofReal (μ ^ 2) →
      CarrierSlowBound Q 1 V (C₁ * ENNReal.ofReal (μ ^ 2)) →
      ∀ {T C : ℝ}, 0 ≤ C → ∀ (W : ℝ → ℝ),
      ContinuousOn W (Ioo (-T) T) → (∀ r ∈ Ioo (-T) T, 0 ≤ W r) →
      ContinuousOn u (Ioo (-T) T) →
      u 0 (.inl j) = 0 → u 0 (.inr (0,j)) = cylinderCut n v₀ →
      let z (r : ℝ) := cylinderCut n z₀ + u r (.inl j)
      (∀ r ∈ Ioo (-T) T,
        P.Fits s (configurationSources s n a (u r)) ∧
        M.Fits s (configurationSources s n a (u r)) ∧
        (∀ k, cylinderCut n (u r k) = u r k) ∧
        HasDerivAt (fun y => u y (.inl j)) (u r (.inr (0,j))) r ∧
        (∀ i : Axis, u r (.inr (i.succ,j)) = cylinderCutDerivative Q n i (z r)) ∧
        HasDerivAt (fun y => u y (.inr (0,j)))
          (cylinderCompressedField P M s n Q a (u r) (.inr (0,j))) r) →
      (∀ r ∈ Ioo (-T) T,
        let Z := configurationSources s n a (u r)
        let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u r) j)
        let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u r (.inr (i.succ,j)))
        ‖Z‖ₑ < δ ∧ ‖cylinderMassSource M s Z‖ ≤ 1 / 2 ∧
        (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) ∧
        (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u r (.inr k)) (l,ξ)) ≤ E) ∧
        ∀ x : Space3,
          |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ C * (μ ^ 2 + μ * W r) ∧
          ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤
            C * (μ ^ 2 + μ * W r)) →
      ∀ (t : ℝ), |t| < T → ∀ (x : Space3) (b : Index),
        let CB := ‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal) + (1 + T) * (C + η) * T
        |carrierPhaseMean (2 * Real.pi)
          (fun θ => (evalMode Q (fun l k => u t (.inr (b,j)) (l,k)) θ x).re)| ≤
          CB * μ ^ 2 + ((1 + T) * C) * μ * ∫ r in Ι 0 t, W r := by
  obtain ⟨δ₁,G₁,hδ₁,hG₁,hAcc⟩ :=
    exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le P s hε hε₁ Q hH hE
  obtain ⟨δ₂,G₂,hδ₂,hG₂,hFlat⟩ :=
    exists_cylinderFlatForcing_ordinaryEight_of_orderTen_le P s hε hε₁ Q hH hE
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  filter_upwards [eventually_carrierCompressed_phaseMean_rates_le hμ hη (max_lt hG₁ hG₂)] with n hmean
  intro a u j z₀ v₀ A V C₀ C₁ hC₀ hC₁ ha hv hA hV T C hC W hW hW₀ hu h₀ h₁ z htraj hb
  refine hmean P M s Q a u j z₀ v₀ A V hC₀ hC₁ ha hv hA hV hC W hW hW₀ hu h₀ h₁ htraj ?_
  intro r hr f U
  obtain ⟨hZ,hm,hZH,hRate,hPhys⟩ := hb r hr
  have h₁ := hAcc n a (u r) j (hZ.trans_le (min_le_left _ _)) hZH hRate
  have h₂ := hFlat n a (u r) j (hZ.trans_le (min_le_right _ _)) hZH hRate
  exact ⟨hm,h₁.trans (le_max_left _ _),h₂.trans (le_max_right _ _),hPhys⟩

/-- Supremum of the physical phase-mean rates over the attained
cylindrical rate components and all spatial points. -/
def carrierReachedMeanRate (n : ℕ) (u : CylinderReducedState) : ℝ :=
  sSup (range fun p : ReducedRate × Space3 => |(carrierCutMeanReadout n p.2 (u (.inr p.1))).re|)

private theorem carrierReachedMeanRate_bddAbove (n : ℕ) (u : CylinderReducedState) :
    BddAbove (range fun p : ReducedRate × Space3 => |(carrierCutMeanReadout n p.2 (u (.inr p.1))).re|) := by
  let C := ‖(auxFourierNormalization : ℂ)‖ * ‖cylinderCutToSource 0 n (Or.inl rfl)‖
  refine ⟨C * ‖u‖,?_⟩
  rintro y ⟨⟨k,x⟩,rfl⟩
  exact (Complex.abs_re_le_norm _).trans ((norm_carrierCutMeanReadout_le_uniform n x _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm u (.inr k)) (by positivity)))

theorem carrierReachedMeanRate_nonneg (n : ℕ) (u : CylinderReducedState) :
    0 ≤ carrierReachedMeanRate n u :=
  (abs_nonneg _).trans (le_csSup (carrierReachedMeanRate_bddAbove n u)
    (mem_range_self (((0,.inr ()) : ReducedRate), (0 : Space3))))

theorem carrierReachedMeanRate_le (n : ℕ) (u : CylinderReducedState) {B : ℝ}
    (hB : ∀ (k : ReducedRate) (x : Space3), |(carrierCutMeanReadout n x (u (.inr k))).re| ≤ B) :
    carrierReachedMeanRate n u ≤ B := by
  apply csSup_le (range_nonempty _)
  rintro y ⟨⟨k,x⟩,rfl⟩
  exact hB k x

theorem abs_carrierCutMeanReadout_le_carrierReachedMeanRate (n : ℕ) (u : CylinderReducedState)
    (k : ReducedRate) (x : Space3) :
    |(carrierCutMeanReadout n x (u (.inr k))).re| ≤ carrierReachedMeanRate n u :=
  le_csSup (carrierReachedMeanRate_bddAbove n u) (mem_range_self (k,x))

/-- The supremum over the unbounded spatial domain is continuous along
a continuous cutoff orbit. The fixed-cutoff operator norm controls
the variation uniformly across spatial points and rate components. -/
theorem continuous_carrierReachedMeanRate (n : ℕ) : Continuous (carrierReachedMeanRate n) := by
  let C := ‖(auxFourierNormalization : ℂ)‖ * ‖cylinderCutToSource 0 n (Or.inl rfl)‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hStep (u v : CylinderReducedState) :
      carrierReachedMeanRate n u ≤ carrierReachedMeanRate n v + C * ‖u-v‖ := by
    apply carrierReachedMeanRate_le
    intro k x
    have he : (carrierCutMeanReadout n x (u (.inr k))).re =
        (carrierCutMeanReadout n x (v (.inr k))).re +
          (carrierCutMeanReadout n x (u (.inr k) - v (.inr k))).re := by
      rw [map_sub,Complex.sub_re,add_sub_cancel]
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add (abs_carrierCutMeanReadout_le_carrierReachedMeanRate n v k x) ?_)
    exact (Complex.abs_re_le_norm _).trans ((norm_carrierCutMeanReadout_le_uniform n x _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u-v) (.inr k)) hC))
  have hLip : LipschitzWith ⟨C,hC⟩ (carrierReachedMeanRate n) :=
    lipschitzWith_iff_norm_sub_le.mpr ?_
  exact hLip.continuous
  intro u v
  change ‖carrierReachedMeanRate n u - carrierReachedMeanRate n v‖ ≤ C * ‖u - v‖
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · rw [← norm_sub_rev]
    linarith only [hStep v u]
  · linarith only [hStep u v]

/-- The tenth-order rate and configuration caps pay the actual two
mean cutoff defects. Given the signed spatial characteristic inequality
and the unprojected physical mean source estimate on that trajectory,
the actual phase mean and the spatial rate obey one coupled bound. -/
theorem eventually_carrierReachedMeanRate_spatial_budget_of_orderTen
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {Q : ℝ} (hQ : 0 ≤ Q)
    {H E : ℝ≥0∞} (hH : H < ∞) (hE : E < ∞) {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (z₀ v₀ : ReducedComponent → CylinderL2) (A V : ReducedComponent → ModeDensity)
      {C₀ C₁ : ℝ≥0∞}, C₀ < ∞ → C₁ < ∞ →
      (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => A j p.1 p.2) →
      (∀ j, ⇑(v₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2) →
      (∀ j, modeSourceNorm 45 1 (A j) ≤ C₀ * ENNReal.ofReal (μ ^ 2)) →
      (∀ j, CarrierSlowBound Q 1 (V j) (C₁ * ENNReal.ofReal (μ ^ 2))) →
      ∀ {T C CD CW : ℝ}, 0 ≤ T → 0 ≤ C → 0 ≤ CD → 0 ≤ CW → ∀ (W : ℝ → ℝ),
      ContinuousOn W (Ioo (-T) T) → (∀ r ∈ Ioo (-T) T, 0 ≤ W r) →
      ContinuousOn u (Ioo (-T) T) →
      (∀ j, u 0 (.inl j) = 0 ∧ u 0 (.inr (0,j)) = cylinderCut n (v₀ j)) →
      let z (r : ℝ) (j : ReducedComponent) := cylinderCut n (z₀ j) + u r (.inl j)
      let B (r : ℝ) := carrierReachedMeanRate n (u r)
      (∀ r ∈ Ioo (-T) T,
        P.Fits s (configurationSources s n a (u r)) ∧ M.Fits s (configurationSources s n a (u r)) ∧
        (∀ k, cylinderCut n (u r k) = u r k) ∧
        ∀ j, HasDerivAt (fun y => u y (.inl j)) (u r (.inr (0,j))) r ∧
        (∀ i : Axis, u r (.inr (i.succ,j)) = cylinderCutDerivative Q n i (z r j)) ∧
        HasDerivAt (fun y => u y (.inr (0,j)))
          (cylinderCompressedField P M s n Q a (u r) (.inr (0,j))) r) →
      (∀ r ∈ Ioo (-T) T,
        let Z := configurationSources s n a (u r)
        ‖Z‖ₑ < δ ∧ ‖cylinderMassSource M s Z‖ ≤ 1 / 2 ∧
        (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) ∧
        (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u r (.inr k)) (l,ξ)) ≤ E) ∧
        ∀ j (x : Space3),
          let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u r) j)
          let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u r (.inr (i.succ,j)))
          |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ C * (μ ^ 2 + μ * W r) ∧
          ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤
            C * (μ ^ 2 + μ * W r)) →
      (∀ r ∈ Ioo (-T) T, W r ≤ CW * μ + CD * Q * μ * ∫ y in Ι 0 r, B y) →
      ∀ t, |t| < T →
      let CB := ‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal) + (1 + T) * (C + η) * T
      let K := max CD ((1 + T) * C)
      W t / μ + B t / μ ^ 2 ≤ (CW + CB) * Real.exp (K * (1 + Q * μ ^ 2) * |t|) := by
  obtain ⟨δ,hδ,hMean⟩ :=
    eventually_carrierCompressed_phaseMean_rates_of_orderTen_le P M s hε hε₁ Q hH hE hμ hη
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hMean] with n hn
  intro a u z₀ v₀ A V C₀ C₁ hC₀ hC₁ ha hv hA hV T C CD CW hT hC hCD hCW W hcW hW₀ hu h₀
    z B hTraj hCaps hW t ht CB K
  have hK : 0 ≤ K := hCD.trans (le_max_left _ _)
  have hCB : 0 ≤ CB := by dsimp [CB]; positivity
  have hcB : ContinuousOn B (Ioo (-T) T) :=
    (continuous_carrierReachedMeanRate n).comp_continuousOn hu
  have hB₀ (r : ℝ) : 0 ≤ B r := carrierReachedMeanRate_nonneg n (u r)
  have hI {D : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo (-T) T)
      (h : ∀ y ∈ Ioo (-T) T, 0 ≤ D y) : 0 ≤ ∫ y in Ι 0 r, D y :=
    setIntegral_nonneg measurableSet_uIoc fun y hy =>
      h y (ordConnected_Ioo.uIcc_subset ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ hr (uIoc_subset_uIcc hy))
  have hW' (r : ℝ) (hr : r ∈ Ioo (-T) T) :
      W r ≤ CW * μ + K * Q * μ * ∫ y in Ι 0 r, B y :=
    (hW r hr).trans (add_le_add le_rfl (by
      gcongr
      · exact hI hr (fun y _ => hB₀ y)
      · exact le_max_left _ _))
  have hB (r : ℝ) (hr : r ∈ Ioo (-T) T) :
      B r ≤ CB * μ ^ 2 + K * μ * ∫ y in Ι 0 r, W y := by
    apply carrierReachedMeanRate_le
    rintro ⟨b,j⟩ x
    have hFlow (y : ℝ) (hy : y ∈ Ioo (-T) T) :=
      And.intro (hTraj y hy).1
        (And.intro (hTraj y hy).2.1 (And.intro (hTraj y hy).2.2.1 ((hTraj y hy).2.2.2 j)))
    have hCap (y : ℝ) (hy : y ∈ Ioo (-T) T) :=
      And.intro (hCaps y hy).1
        (And.intro (hCaps y hy).2.1 (And.intro (hCaps y hy).2.2.1
          (And.intro (hCaps y hy).2.2.2.1 ((hCaps y hy).2.2.2.2 j))))
    have hm := hn a u j (z₀ j) (v₀ j) (A j) (V j) hC₀ hC₁ (ha j) (hv j) (hA j) (hV j)
      hC W hcW hW₀ hu (h₀ j).1 (h₀ j).2 hFlow hCap r (abs_lt.mpr hr) x b
    have he : carrierPhaseMean (2 * Real.pi)
        (fun θ => (evalMode Q (fun l k => u r (.inr (b,j)) (l,k)) θ x).re) =
      (carrierCutMeanReadout n x (u r (.inr (b,j)))).re := by
      simpa only [(hTraj r hr).2.2.1 (.inr (b,j))] using
        (carrierPhaseMean_evalMode_cylinderCut Q n (u r (.inr (b,j))) x)
    rw [he] at hm
    refine hm.trans (add_le_add le_rfl ?_)
    gcongr
    · exact hI hr hW₀
    · exact le_max_right _ _
  exact carrier_longitudinal_budget_bound hμ hQ hK hCW hCB W B hcW hcB
    (fun r hr => ⟨hW₀ r hr,hB₀ r⟩) hW' hB ht

end QG.Scalar.Geometry.AuxiliaryPrice
