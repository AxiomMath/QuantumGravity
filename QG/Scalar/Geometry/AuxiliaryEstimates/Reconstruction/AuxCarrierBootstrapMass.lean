import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTaylorSourcePrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledSourceComparison
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialWeakFlux

/-! Small divided mass price from an explicitly weighted rescaled
bootstrap and compatible localized entrance data. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem tendsto_weakScale_power {b : ℝ} (hb : b < 1/2) :
    Tendsto (fun S : ℝ => S ^ b * weakScale S) atTop (𝓝 0) := by
  have h := isLittleO_log_rpow_rpow_atTop (1 / 10) (show (0 : ℝ) < 1/2 - b by linarith)
  refine h.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  rw [weakScale, ← mul_assoc, ← Real.rpow_add hS, div_eq_mul_inv, mul_comm,
    ← Real.rpow_neg hS.le]
  congr 1
  ring

private theorem carrierBootstrapScale_tendsto_zero (d : ℕ) (γ b : ℝ)
    (h : γ * (d : ℝ) + b < 1/2) :
    Tendsto (fun S : ℝ => ((S ^ (-γ)) ^ d)⁻¹ * (S ^ b * weakScale S)) atTop (𝓝 0) := by
  refine (tendsto_weakScale_power h).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  rw [← Real.rpow_mul_natCast hS.le, ← Real.rpow_neg hS.le, ← mul_assoc, ← Real.rpow_add hS]
  congr 2
  ring

private abbrev rescaledStatePrice (ε : ℝ) (s : ℕ) (v : CylinderL2) : ℝ≥0∞ :=
  eLpNorm (cylinderRescaledMode ε s (fun l k => v (l,k))) 2 phaseFrequencyMeasure

set_option maxHeartbeats 1400000 in
/-- A fixed rescaled bootstrap with exponent growth `b` supplies the
ordinary and divided mass bounds uniformly over carrier and cutoff.
The loss is exactly `2*(s+2)*γ`, paid by the extra Sobolev order and
the weak-scale decay. Translation moments supply finiteness only. -/
theorem eventually_carrierMassSource_bootstrap_le {s m : ℕ} (hs : 0 < s) (hsm : 2*m ≤ s)
    (M : ReducedMassTaylor) {γ b C : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hdecay : γ * ((2*(s+2) : ℕ) : ℝ) + b < 1/2) :
    ∀ᶠ S : ℝ in atTop, ∀ (n : ℕ) (Q : ℝ)
      (a : ReducedComponent → HarmonicLp 1) (aGrad : Axis → ReducedComponent → HarmonicLp 1)
      (v₀ : ReducedRate → CylinderL2) (u : CylinderReducedState),
      let ε := S ^ (-γ)
      let A := configurationSources s n a u
      let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum A
      let c := C * weakScale S
      let vprice := ENNReal.ofReal (C * (S ^ b * weakScale S))
      (∀ j, ‖a j‖ ≤ c) →
      (∀ i j, ‖aGrad i j‖ ≤ c) →
      (∀ (i : Axis) j, ‖cylinderCutToSource s n (Or.inl rfl) (v₀ (i.succ,j))‖ ≤ c) →
      (∀ j, rescaledStatePrice ε (s+2) (u (.inl j)) ≤ vprice) →
      (∀ (i : Axis) j, rescaledStatePrice ε (s+2) (u (.inr (i.succ,j))) ≤ vprice) →
      (∀ i j l, sourceDensity s (aGrad i j) l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l) →
      (∀ j, cylinderCut n (u (.inl j)) = u (.inl j)) →
      (∀ i j, u (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
        cylinderCutDerivative Q n i (u (.inl j))) →
      (∀ i j, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s (A j)) 1 < (∞ : ℝ≥0∞)) →
      (∀ i j, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s (A j)) 2 < (∞ : ℝ≥0∞)) →
      (∀ i, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s B) 1 < (∞ : ℝ≥0∞)) →
      (∀ i, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s B) 2 < (∞ : ℝ≥0∞)) →
      carrierDividedCoefficientPrice ε Q m (cylinderMassSource M s A) ≤ 1/2 ∧
      ‖cylinderMassSource M s A‖ₑ ≤ 1/2 := by
  obtain ⟨δ,L,hδ,hL,hM⟩ := exists_carrierMassSource_divided_rescaled_le hs hsm M
  obtain ⟨K,hK,hCut⟩ := exists_cylinderCutToSource_rescaled_bound
  let p (S : ℝ) := K.toReal * C * ((((S ^ (-γ)) ^ (2*(s+2)))⁻¹) * (S ^ b * weakScale S))
  let c (S : ℝ) := C * weakScale S
  have hp : Tendsto p atTop (𝓝 0) := by
    simpa only [mul_zero] using (carrierBootstrapScale_tendsto_zero (2*(s+2)) γ b hdecay).const_mul (K.toReal * C)
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [mul_zero] using weakScale_tendsto_zero.const_mul C
  have hA_lim : Tendsto (fun S => c S + p S) atTop (𝓝 0) := by simpa only [add_zero] using hc.add hp
  have hV_lim : Tendsto (fun S => L * ((c S + p S) + 3 * (2*c S + p S))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hA_lim.add (((hc.const_mul 2).add hp).const_mul 3)).const_mul L
  filter_upwards [eventually_ge_atTop (1 : ℝ), hA_lim.eventually_lt_const hδ,
    hV_lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with S hS hSmall hHalf
  intro n Q a aGrad v₀ u ε A B c' vprice ha hGrad hv₀ hu hU hComp hProj hState hA₁ hA₂ hB₁ hB₂
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hS) _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (neg_nonpos.mpr hγ)
  have hcS : 0 ≤ c S := mul_nonneg hC (weakScale_nonneg hS)
  have hpS : 0 ≤ p S := by
    dsimp [p]
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hC)
      (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hS) _) (weakScale_nonneg hS)))
  let T := cylinderCutToSource s n (p := 1) (Or.inl rfl)
  have hT (v : CylinderL2) (hv : rescaledStatePrice ε (s+2) v ≤ vprice) : ‖T v‖ ≤ p S := by
    have h := (hCut hε hε₁ s n v (Or.inl rfl)).trans (mul_le_mul' le_rfl hv)
    have hcap : (K * ENNReal.ofReal ((ε ^ (2*(s+2)))⁻¹) * vprice) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have h' := ENNReal.toReal_mono hcap h
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ((ε ^ (2*(s+2)))⁻¹))] at h'
    change ‖T v‖ ≤ _ at h'
    dsimp [vprice] at h'
    rw [ENNReal.toReal_ofReal (mul_nonneg hC
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hS) _) (weakScale_nonneg hS)))] at h'
    calc
      _ ≤ _ := h'
      _ = p S := by dsimp [p, ε]; ring
  let V (i : Axis) (j : ReducedComponent) := aGrad i j + (T (u (.inr (i.succ,j))) - T (v₀ (i.succ,j)))
  have hA : ‖A‖ ≤ c S + p S :=
    (pi_norm_le_iff_of_nonneg (add_nonneg hcS hpS)).mpr fun j =>
      (norm_add_le _ _).trans (add_le_add (ha j) (hT _ (hu j)))
  have hV (i : Axis) : ‖V i‖ ≤ 2*c S+p S := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*c S+p S)).mpr
    intro j
    calc
      ‖V i j‖ ≤ ‖aGrad i j‖ + (‖T (u (.inr (i.succ,j)))‖ + ‖T (v₀ (i.succ,j))‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      _ ≤ c S + (p S+c S) := add_le_add (hGrad i j) (add_le_add (hT _ (hU i j)) (hv₀ i j))
      _ = _ := by ring
  have hCompat (i : Axis) (j : ReducedComponent) (l : ℤ) :
      sourceDensity s (V i j) l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (A j)) l :=
    sourceDensity_configurationSources_physicalGradient s n Q a (aGrad i) v₀ u i j
      (hComp i j) (hProj j) (hState i j) l
  have hsum : (∑ i : Axis, ‖V i‖) ≤ 3*(2*c S+p S) := by
    calc
      _ ≤ ∑ _i : Axis, (2*c S+p S) := Finset.sum_le_sum fun i _ => hV i
      _ = _ := by simp [Finset.sum_const, Axis, mul_add]
  have hPrice := hM n a u (show |ε| ≤ 1 by simpa only [abs_of_pos hε] using hε₁) Q V
    (hA.trans_lt hSmall) hCompat hA₁ hA₂ hB₁ hB₂
  have hFinal : carrierDividedCoefficientPrice ε Q m (cylinderMassSource M s A) ≤ 1/2 := by
    refine hPrice.trans ?_
    have hReal := (mul_le_mul_of_nonneg_left (add_le_add hA hsum) hL.le).trans hHalf.le
    exact (ENNReal.ofReal_le_ofReal hReal).trans_eq
      (by rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat])
  exact ⟨hFinal,(enorm_le_carrierDividedCoefficientPrice ε Q m _).trans hFinal⟩

end QG.Scalar.Geometry.AuxiliaryPrice
