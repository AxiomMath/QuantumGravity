import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanClosure
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCompressionBudget

/-! Signed phase-mean rates on the compressed Einstein–scalar trajectory. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- At a fixed positive weak scale, a common ordinary order-eight Fourier
bound supplies one cutoff threshold for both defects, uniformly on each
signed compressed slab. The phase mean of every reached rate then uses the
same envelope from the unprojected forcing and the quadratic entrance. -/
theorem eventually_carrierCompressed_phaseMean_rates_le {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    {G : ℝ≥0∞} (hG : G < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
      (s : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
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
        let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u r) j)
        let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u r (.inr (i.succ,j)))
        ‖cylinderMassSource M s (configurationSources s n a (u r))‖ ≤ 1 / 2 ∧
        eLpNorm (cylinderWeightedMode 4 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G ∧
        eLpNorm (cylinderWeightedMode 4 (fun l k => U (l,k))) 2 phaseFrequencyMeasure ≤ G ∧
        ∀ x : Space3,
          |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ C * (μ ^ 2 + μ * W r) ∧
          ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤
            C * (μ ^ 2 + μ * W r)) →
      ∀ (t : ℝ), |t| < T → ∀ (x : Space3) (b : Index),
        let CB := ‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal) + (1 + T) * (C + η) * T
        |carrierPhaseMean (2 * Real.pi)
          (fun θ => (evalMode Q (fun l k => u t (.inr (b,j)) (l,k)) θ x).re)| ≤
          CB * μ ^ 2 + ((1 + T) * C) * μ * ∫ r in Ι 0 t, W r := by
  filter_upwards [eventually_carrierCompressedMeanSource_bounds hμ hη hG] with n hsource
  intro c P M s Q a u j z₀ v₀ A V C₀ C₁ hC₀ hC₁ ha hv hA hV T C hC W hW hW₀ hu h₀ h₁
  dsimp only
  intro htraj hbudget t ht x b
  let z (r : ℝ) := cylinderCut n z₀ + u r (.inl j)
  let v (r : ℝ) := u r (.inr (0,j))
  let F (r : ℝ) := cylinderCompressedWaveForcing P M s n Q a (u r) j
  have hF : ContinuousOn F (Ioo (-T) T) := by
    intro r hr
    obtain ⟨hP, hM, _, _, _, _⟩ := htraj r hr
    have hm := (hbudget r hr).1.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
    have hfield := (contDiffAt_cylinderCompressedField P M s n Q a hP hM hm).continuousAt
      |>.comp_continuousWithinAt (hu r hr)
    have hflat : ContinuousOn
        (fun y => ∑ i : Axis, cylinderCutDerivative Q n i (u y (.inr (i.succ,j)))) (Ioo (-T) T) :=
      continuousOn_finsetSum _ fun i _ => (cylinderCutDerivative Q n i).continuous.comp_continuousOn
        (continuousOn_pi.mp hu (.inr (i.succ,j)))
    exact (continuousWithinAt_pi.mp hfield (.inr (0,j))).sub (hflat r hr)
  let R := (|t| + T) / 2
  have htR : |t| < R := by dsimp only [R]; linarith
  have hR : R < T := by dsimp only [R]; linarith
  have hR₀ := (abs_nonneg t).trans_lt htR
  have hRT : Icc (-R) R ⊆ Ioo (-T) T := fun _ hr =>
    ⟨(neg_lt_neg hR).trans_le hr.1, hr.2.trans_lt hR⟩
  have hRR : Ioo (-R) R ⊆ Ioo (-T) T := Ioo_subset_Icc_self.trans hRT
  let Fext := IccExtend (show -R ≤ R by linarith) (fun r : Icc (-R) R => F r)
  have hFext : Continuous Fext := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp (hF.mono hRT))
  have hF_eq (r : ℝ) (hr : r ∈ Icc (-R) R) : Fext r = F r := IccExtend_of_mem _ _ hr
  have hproj (r : ℝ) (hr : r ∈ Ioo (-R) R) : cylinderCut n (z r) = z r := by
    simp only [z, map_add, cylinderCut_idem, (htraj r (hRR hr)).2.2.1 (.inl j)]
  have hz (r : ℝ) (hr : r ∈ Ioo (-R) R) : HasDerivAt z (v r) r :=
    ((htraj r (hRR hr)).2.2.2.1).const_add _
  have hvel (r : ℝ) (hr : r ∈ Ioo (-R) R) :
      HasDerivAt v (-cylinderCutWaveFrequencySq Q n (z r) + Fext r) r := by
    obtain ⟨_, _, _, _, hgrad, hder⟩ := htraj r (hRR hr)
    refine hder.congr_deriv ?_
    rw [hF_eq r (Ioo_subset_Icc_self hr)]
    unfold F cylinderCompressedWaveForcing
    simp only [hgrad, sum_cylinderCutDerivative_sq]
    abel
  have hsub : uIcc 0 t ⊆ Icc (-R) R :=
    ordConnected_Icc.uIcc_subset ⟨by linarith, hR₀.le⟩ (Ioo_subset_Icc_self (abs_lt.mp htR))
  have hf (r : ℝ) (hr : r ∈ uIcc 0 t) (y : Space3) :
      |carrierRealMean n Fext r y| ≤ C * (μ ^ 2 + μ * W r) + η * μ ^ 2 ∧
        ‖carrierCutRealMeanGradient n Fext (r,y)‖ ≤ C * (μ ^ 2 + μ * W r) + η * μ ^ 2 := by
    obtain ⟨hm, hf, hU, hmean⟩ := hbudget r (hRT (hsub hr))
    have hb := hsource P M s Q a (u r) j y _ _ hm hf hU (hmean y).1 (hmean y).2
    have he : carrierRealMean n Fext r = carrierRealMean n (fun _ => F r) 0 := by
      funext x
      simp only [carrierRealMean, hF_eq r (hsub hr)]
    refine ⟨(congrArg (fun g => |g y|) he).le.trans hb.1, ?_⟩
    rw [← (hasFDerivAt_carrierRealMean_space n Fext r y).fderiv, he,
      (hasFDerivAt_carrierRealMean_space n (fun _ => F r) 0 y).fderiv]
    exact hb.2
  have hbound := carrierRealMean_signed_weak_rates_le Q n htR hC hη.le x z v Fext hproj hz hvel hFext
    z₀ v₀ A V ha hv (by simp only [z, h₀, add_zero]) h₁ hC₀ hC₁ hA hV W (fun _ => η * μ ^ 2)
    (hW.mono (hsub.trans hRT)) continuousOn_const (fun _ _ => le_rfl)
    (fun r hr y => (hf r hr y).1) (fun r hr y => (hf r hr y).2)
  let K := (‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal) + (1 + R) * (C + η) * R) * μ ^ 2 +
    (1 + R) * C * μ * ∫ r in Ι 0 t, W r
  have hrate := Fin.cases
    (motive := fun b : Index => |carrierPhaseMean (2 * Real.pi)
        (fun θ => (evalMode Q (fun l k => cylinderCut n (u t (.inr (b,j))) (l,k)) θ x).re)| ≤ K)
    (by rw [carrierPhaseMean_evalMode_cylinderCut]; exact hbound.1)
    (fun i => by
      rw [← carrierCutRealMeanGradient_eq_carrierPhaseMean_rate Q n z _ t x i
        ((htraj t (abs_lt.mp ht)).2.2.2.2.1 i)]
      exact hbound.2 i) b
  rw [(htraj t (abs_lt.mp ht)).2.2.1 (.inr (b,j))] at hrate
  refine hrate.trans ?_
  dsimp only [K]
  have hI : 0 ≤ ∫ r in Ι 0 t, W r :=
    setIntegral_nonneg measurableSet_uIoc fun r hr => hW₀ r (hRT (hsub (uIoc_subset_uIcc hr)))
  refine add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (sq_nonneg μ))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 1 + R ≤ 1 + T) hC) hμ.le) hI)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hC hη.le)) hR.le
    hR₀.le (mul_nonneg (by linarith) (add_nonneg hC hη.le))

end QG.Scalar.Geometry.AuxiliaryPrice
