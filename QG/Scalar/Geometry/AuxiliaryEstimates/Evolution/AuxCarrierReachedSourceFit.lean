import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-! The reached configuration on the carrier bootstrap stays inside
the simultaneous harmonic Taylor fits, uniformly in the cutoff. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierBootstrapScale_tendsto_zero from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-- A common rescaled configuration bootstrap gives an arbitrarily
small harmonic source, with the exact spatial loss and no cutoff loss. -/
theorem eventually_carrierConfigurationSources_bootstrap_fits {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ)
    {γ b C δ : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hdecay : γ * ((2*(s+2) : ℕ) : ℝ) + b < 1/2) :
    ∀ᶠ S : ℝ in atTop, ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      (∀ j, ‖a j‖ ≤ C * weakScale S) →
      (∀ j, eLpNorm (cylinderRescaledMode (S ^ (-γ)) (s+2) (fun l k => u (.inl j) (l,k)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (C * (S ^ b * weakScale S))) →
      let A := configurationSources s n a u
      ‖A‖ < δ ∧ P.Fits s A ∧ M.Fits s A ∧ ‖cylinderMassSource M s A‖ < 1/2 ∧
        ∀ j, modeSourceNorm 0 1 (sourceDensity s (A j)) ≤ ENNReal.ofReal δ := by
  obtain ⟨r,hr,hnear⟩ := Metric.mem_nhds_iff.mp (eventually_cylinderCompressed_nearFlat P M s)
  obtain ⟨K,hK,hBound⟩ := exists_cylinderCutToSource_rescaled_bound
  let p (S : ℝ) := K.toReal * C * ((((S ^ (-γ)) ^ (2*(s+2)))⁻¹) * (S ^ b * weakScale S))
  let e (S : ℝ) := C * weakScale S
  have hp : Tendsto p atTop (𝓝 0) := by
    simpa only [mul_zero] using (carrierBootstrapScale_tendsto_zero (2*(s+2)) γ b hdecay).const_mul (K.toReal * C)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using weakScale_tendsto_zero.const_mul C
  have hlim : Tendsto (fun S => e S + p S) atTop (𝓝 0) := by simpa only [add_zero] using he.add hp
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually_lt_const (lt_min hδ hr)] with S hS hs
  intro n a u ha hu A
  let ε := S ^ (-γ)
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hS) _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (neg_nonpos.mpr hγ)
  have heS : 0 ≤ e S := mul_nonneg hC (weakScale_nonneg hS)
  have hB : 0 ≤ C * (S ^ b * weakScale S) := by
    have hw := weakScale_nonneg hS
    have hSp : 0 ≤ S ^ b := Real.rpow_nonneg (zero_le_one.trans hS) _
    positivity
  have hE : 0 ≤ (ε ^ (2*(s+2)))⁻¹ := by positivity
  have hpS : 0 ≤ p S := by
    dsimp only [p]
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hC)
      (mul_nonneg hE (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hS) _) (weakScale_nonneg hS)))
  have hCut (j : ReducedComponent) : ‖cylinderCutToSource s n (Or.inl rfl) (u (.inl j))‖ ≤ p S := by
    have h := (hBound hε hε₁ s n (u (.inl j)) (Or.inl rfl)).trans (mul_le_mul' le_rfl (hu j))
    have hf : K * ENNReal.ofReal ((ε ^ (2*(s+2)))⁻¹) * ENNReal.ofReal (C * (S ^ b * weakScale S)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have hn := ENNReal.toReal_mono hf h
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hE,
      ENNReal.toReal_ofReal hB] at hn
    exact hn.trans_eq (by dsimp [p, ε]; ring)
  have hA : ‖A‖ ≤ e S + p S := (pi_norm_le_iff_of_nonneg (add_nonneg heS hpS)).mpr
    (fun j => (norm_add_le _ _).trans (add_le_add (ha j) (hCut j)))
  have hAδ : ‖A‖ < δ := hA.trans_lt (hs.trans_le (min_le_left _ _))
  have hAr : A ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    exact hA.trans_lt (hs.trans_le (min_le_right _ _))
  obtain ⟨hP,hM,hMass⟩ := hnear hAr
  refine ⟨hAδ,hP,hM,hMass,?_⟩
  intro j
  refine (modeSourceNorm_order_mono (Nat.zero_le s) 1 (sourceDensity s (A j))).trans ?_
  rw [modeSourceNorm_sourceDensity, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_le_pi_norm A j).trans hAδ.le)

end QG.Scalar.Geometry.AuxiliaryPrice
