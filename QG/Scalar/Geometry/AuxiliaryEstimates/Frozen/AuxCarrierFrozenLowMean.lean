import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowMeanEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanClosure
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCompressionBudget

/-! Signed phase-mean rates on the compressed Einstein–scalar trajectory. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

/-- At a fixed positive weak scale, a common ordinary order-eight Fourier
bound supplies one cutoff threshold for both defects, uniformly on each
signed compressed slab. The phase mean of every reached rate then uses the
same envelope from the unprojected forcing and the quadratic entrance. -/
theorem eventually_carrierCompressed_phaseMean_rates_le_of_frozen_split {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    {G : ℝ≥0∞} (hG : G < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
      (s : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (j : ReducedComponent) (g₀ : Axis → CylinderL2) (v₀ : CylinderL2) (V : ModeDensity)
      {B : ℝ} {C₁ : ℝ≥0∞}, 0 ≤ B → C₁ < ∞ →
      (∀ b, (fun ξ => g₀ b (0,ξ)) =ᵐ[volume]
        phaseModeDerivative Q b (sourceDensity s (a j)) 0) →
      (⇑v₀ =ᵐ[phaseFrequencyMeasure] fun p => V p.1 p.2) →
      modeSourceNorm 3 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B*μ^2) →
      CarrierSlowBound Q 1 V (C₁ * ENNReal.ofReal (μ ^ 2)) →
      ∀ {T C : ℝ}, 0 ≤ C → ∀ (W : ℝ → ℝ),
      ContinuousOn W (Ioo (-T) T) → (∀ r ∈ Ioo (-T) T, 0 ≤ W r) →
      ContinuousOn u (Ioo (-T) T) →
      u 0 (.inl j) = 0 → u 0 (.inr (0,j)) = cylinderCut n v₀ →
      let z (r : ℝ) := u r (.inl j)
      (∀ r ∈ Ioo (-T) T,
        P.Fits s (configurationSources s n a (u r)) ∧
        M.Fits s (configurationSources s n a (u r)) ∧
        (∀ k, cylinderCut n (u r k) = u r k) ∧
        HasDerivAt (fun y => u y (.inl j)) (u r (.inr (0,j))) r ∧
        (∀ i : Axis, u r (.inr (i.succ,j)) = cylinderCut n (g₀ i) + cylinderCutDerivative Q n i (z r)) ∧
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
        let N := ‖(auxFourierNormalization : ℂ)‖
        let J := ∑ i : Axis, ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖
        let D := (Fintype.card Axis : ℝ) * N * max 1 J * B
        let CB := N * (C₁.toReal + B) + (1 + T) * (C + (η + D)) * T
        |carrierPhaseMean (2 * Real.pi)
          (fun θ => (evalMode Q (fun l k => u t (.inr (b,j)) (l,k)) θ x).re)| ≤
          CB * μ ^ 2 + ((1 + T) * C) * μ * ∫ r in Ι 0 t, W r := by
  filter_upwards [eventually_carrierCompressedMeanSource_bounds hμ hη hG] with n hsource
  intro c P M s Q a u j g₀ v₀ V B C₁ hB hC₁ hg hv hA hV T C hC W hW hW₀ hu h₀ h₁
    z htraj hbudget t ht x b N J D CB
  let v (r : ℝ) := u r (.inr (0,j))
  let A := ∑ i : Axis, cylinderCutDerivative Q n i (g₀ i)
  let F₀ (r : ℝ) := cylinderCompressedWaveForcing P M s n Q a (u r) j
  let F (r : ℝ) := F₀ r + A
  have hF₀ : ContinuousOn F₀ (Ioo (-T) T) := by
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
  have hF : ContinuousOn F (Ioo (-T) T) := hF₀.add continuousOn_const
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
    exact (htraj r (hRR hr)).2.2.1 (.inl j)
  have hz (r : ℝ) (hr : r ∈ Ioo (-R) R) : HasDerivAt z (v r) r :=
    (htraj r (hRR hr)).2.2.2.1
  have hvel (r : ℝ) (hr : r ∈ Ioo (-R) R) :
      HasDerivAt v (-cylinderCutWaveFrequencySq Q n (z r) + Fext r) r := by
    obtain ⟨_, _, _, _, hgrad, hder⟩ := htraj r (hRR hr)
    refine hder.congr_deriv ?_
    rw [hF_eq r (Ioo_subset_Icc_self hr)]
    simp only [F,F₀,A,cylinderCompressedWaveForcing,hgrad,map_add,
      cylinderCutDerivative_cut_input,Finset.sum_add_distrib,sum_cylinderCutDerivative_sq]
    abel
  have hsub : uIcc 0 t ⊆ Icc (-R) R :=
    ordConnected_Icc.uIcc_subset ⟨by linarith, hR₀.le⟩ (Ioo_subset_Icc_self (abs_lt.mp htR))
  obtain ⟨hEntryRate,hEntryForce,hEntryGrad⟩ := frozen_entrance_mean_rows Q n g₀
    (sourceDensity s (a j)) (sourceDensity_measurable s (a j)) hg (mul_nonneg hB (sq_nonneg μ)) hA
  have hD : 0 ≤ D := by dsimp only [D,N]; positivity
  have hForceBound y : |carrierRealMean n (fun _ => A) 0 y| ≤ D * μ^2 := by
    refine (hEntryForce y).trans ?_
    dsimp only [D]
    calc
      _ = (Fintype.card Axis : ℝ)*N*1*B*μ^2 := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hGradBound y : ‖carrierCutRealMeanGradient n (fun _ => A) (0,y)‖ ≤ D * μ^2 := by
    refine (hEntryGrad y).trans ?_
    dsimp only [D]
    calc
      _ = (Fintype.card Axis : ℝ)*N*J*B*μ^2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hAvg (r : ℝ) (hr : r ∈ uIcc 0 t) :
      carrierRealMean n Fext r = fun y => carrierRealMean n (fun _ => F₀ r) 0 y +
        carrierRealMean n (fun _ => A) 0 y := by
    funext y
    simp only [carrierRealMean,hF_eq r (hsub hr),F,map_add,Complex.add_re]
  have hGrad (r : ℝ) (hr : r ∈ uIcc 0 t) (y : Space3) :
      carrierCutRealMeanGradient n Fext (r,y) =
        carrierCutRealMeanGradient n (fun _ => F₀ r) (0,y) +
        carrierCutRealMeanGradient n (fun _ => A) (0,y) := by
    have hm := hasFDerivAt_carrierRealMean_space n Fext r y
    rw [hAvg r hr] at hm
    exact hm.unique
      ((hasFDerivAt_carrierRealMean_space n (fun _ => F₀ r) 0 y).add
        (hasFDerivAt_carrierRealMean_space n (fun _ => A) 0 y))
  have hf (r : ℝ) (hr : r ∈ uIcc 0 t) (y : Space3) :
      |carrierRealMean n Fext r y| ≤ C * (μ ^ 2 + μ * W r) + (η+D) * μ ^ 2 ∧
        ‖carrierCutRealMeanGradient n Fext (r,y)‖ ≤ C * (μ ^ 2 + μ * W r) + (η+D) * μ ^ 2 := by
    obtain ⟨hm, hf, hU, hmean⟩ := hbudget r (hRT (hsub hr))
    have hb := hsource P M s Q a (u r) j y _ _ hm hf hU (hmean y).1 (hmean y).2
    rw [hAvg r hr, hGrad r hr y]
    exact ⟨((abs_add_le _ _).trans (add_le_add hb.1 (hForceBound y))).trans_eq (by ring),
      ((norm_add_le _ _).trans (add_le_add hb.2 (hGradBound y))).trans_eq (by ring)⟩
  have hzero : ⇑(0 : CylinderL2) =ᵐ[phaseFrequencyMeasure] fun _ => (0 : ℂ) := Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure
  have hprice₀ : modeSourceNorm 45 1 (0 : ModeDensity) = 0 := by
    have h (l : ℤ) : weightedMode 45 (0 : ModeDensity) l = 0 := by
      ext ξ; simp [weightedMode]
    simp only [modeSourceNorm,h,eLpNorm_zero,tsum_zero]
  have hbound := carrierRealMean_signed_weak_rates_le Q n htR hC (add_nonneg hη.le hD)
    x z v Fext hproj hz hvel hFext 0 v₀ 0 V hzero hv
    (by simp [z,h₀]) h₁ (C₀ := 0) (by simp) hC₁ (by simp [hprice₀])
    hV W (fun _ => (η+D) * μ ^ 2) (hW.mono (hsub.trans hRT)) continuousOn_const
    (fun _ _ => le_rfl) (fun r hr y => (hf r hr y).1) (fun r hr y => (hf r hr y).2)
  let K := (N*C₁.toReal + (1+R)*(C+(η+D))*R) * μ^2 + (1+R)*C*μ * ∫ r in Ι 0 t, W r
  have hTime : |carrierRealMean n v t x| ≤ K := by
    simpa only [K,N,ENNReal.toReal_zero,zero_add] using hbound.1
  have hSpace i : |carrierCutRealMeanGradient n z (t,x) (axis i)| ≤ K := by
    simpa only [K,N,ENNReal.toReal_zero,zero_add] using hbound.2 i
  have hrate := Fin.cases
    (motive := fun b : Index => |carrierPhaseMean (2 * Real.pi)
        (fun θ => (evalMode Q (fun l k => cylinderCut n (u t (.inr (b,j))) (l,k)) θ x).re)| ≤
      K + N * (B*μ^2))
    (by rw [carrierPhaseMean_evalMode_cylinderCut]; exact hTime.trans (le_add_of_nonneg_right (by positivity)))
    (fun i => by
      rw [carrierPhaseMean_evalMode_cylinderCut, (htraj t (abs_lt.mp ht)).2.2.2.2.1 i,map_add,Complex.add_re]
      have he := carrierCutRealMeanGradient_eq_carrierPhaseMean_rate Q n z
        (cylinderCutDerivative Q n i (z t)) t x i rfl
      rw [carrierPhaseMean_evalMode_cylinderCut] at he
      rw [← he]
      have hentry := hEntryRate x i
      have hc : carrierCutMeanReadout n x (cylinderCut n (g₀ i)) = carrierCutMeanReadout n x (g₀ i) := by
        rw [carrierCutMeanReadout_apply,cylinderCut_idem,← carrierCutMeanReadout_apply]
      rw [hc]
      exact ((abs_add_le _ _).trans (add_le_add hentry (hSpace i))).trans_eq (add_comm _ _)) b
  rw [(htraj t (abs_lt.mp ht)).2.2.1 (.inr (b,j))] at hrate
  refine hrate.trans ?_
  rw [show K + N*(B*μ^2) =
    (N*(C₁.toReal+B)+(1+R)*(C+(η+D))*R)*μ^2 + (1+R)*C*μ*∫ r in Ι 0 t, W r by
    dsimp only [K]; ring]
  have hI : 0 ≤ ∫ r in Ι 0 t, W r :=
    setIntegral_nonneg measurableSet_uIoc fun r hr => hW₀ r (hRT (hsub (uIoc_subset_uIcc hr)))
  refine add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (sq_nonneg μ))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 1 + R ≤ 1 + T) hC) hμ.le) hI)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hC (add_nonneg hη.le hD))) hR.le
    hR₀.le (mul_nonneg (by linarith) (add_nonneg hC (add_nonneg hη.le hD)))

end QG.Scalar.Geometry.AuxiliaryPrice
