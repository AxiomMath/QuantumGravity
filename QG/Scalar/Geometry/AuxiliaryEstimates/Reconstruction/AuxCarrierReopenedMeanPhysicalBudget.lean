import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanBudget

/-! Estimates of the signed inhomogeneous mean with the homogeneous
mean kept as the exact free evolution of the entrance jet. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private continuous_carrierCutMeanReadout_joint hasDerivAt_axis_carrierRealMean_fixed
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanBudget
open private cylinderCutWaveCosRate cylinderCutWaveCos_hasDerivAt
  from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderFreeWave

set_option maxRecDepth 5000
set_option maxHeartbeats 5500000

/-- The actual projected mean rates differ from the free evolution of
the same initial data by the signed Kirchhoff forcing budget. -/
theorem carrierRealMean_signed_rates_sub_homogeneous_le (Q : ℝ) (n : ℕ)
    {t T : ℝ} (ht : |t| < T) (x : Space3) (u v F : ℝ → CylinderL2)
    (hproj : ∀ s ∈ Ioo (-T) T, cylinderCut n (u s) = u s)
    (hu : ∀ s ∈ Ioo (-T) T, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Ioo (-T) T, HasDerivAt v (-cylinderCutWaveFrequencySq Q n (u s) + F s) s)
    (hF : Continuous F)
    (M N : ℝ → ℝ) (hM : ContinuousOn M (uIcc 0 t)) (hN : ContinuousOn N (uIcc 0 t))
    (hFM : ∀ s ∈ uIcc 0 t, ∀ y, |carrierRealMean n F s y| ≤ M s)
    (hDN : ∀ s ∈ uIcc 0 t, ∀ y, ‖carrierCutRealMeanGradient n F (s,y)‖ ≤ N s) :
    let V (s : ℝ) := cylinderCutWaveCosRate Q n s (u 0) + cylinderCutWaveCos Q n s (v 0)
    let U (s : ℝ) := cylinderCutWaveCos Q n s (u 0) + cylinderCutWaveSine Q n s (v 0)
    let D := ∫ s in Ι 0 t, (M s + T * N s)
    |carrierRealMean n v t x - carrierRealMean n V t x| ≤ D ∧
      ∀ i : Axis, |(carrierCutRealMeanGradient n u (t,x)) (axis i) -
        (carrierCutRealMeanGradient n U (t,x)) (axis i)| ≤ D := by
  intro V U D
  let P := Ioo (-T) T
  have ht' : t ∈ P := abs_lt.mp ht
  have hT : 0 < T := (abs_nonneg t).trans_lt ht
  have hin (r : ℝ) (hr : r ∈ P) : uIcc 0 r ⊆ P := ordConnected_Ioo.uIcc_subset
    ⟨neg_lt_zero.mpr hT, hT⟩ hr
  have hEq (r : ℝ) (hr : r ∈ P) (y : Space3) := carrierRealMean_eq_duhamel Q n r y u v F
    (hproj r hr) (fun s hs => hu s (hin r hr hs)) (fun s hs => hv s (hin r hr hs)) hF
  let F₀ (p : ℝ × Space3) := carrierRealMean n F p.1 p.2
  let L := carrierCutRealMeanGradient n F
  have hF₀ : Continuous F₀ :=
    Complex.continuous_re.comp (continuous_carrierCutMeanReadout_joint n F hF)
  have hL : Continuous L := continuous_carrierCutRealMeanGradient n F hF
  have hFD (s : ℝ) (y : Space3) : HasFDerivAt (fun z => F₀ (s,z)) (L (s,y)) y :=
    hasFDerivAt_carrierRealMean_space n F s y
  constructor
  · have hTime := abs_deriv_carrierKirchhoff_time_le ht.le x F₀ L hF₀ hL hFD M N hM hN hFM hDN
    let R := ContinuousLinearMap.restrictScalarsL ℂ (E := CylinderL2) (F := CylinderL2) ℝ ℝ
    let A := Complex.reCLM.comp ((carrierCutMeanReadout n x).restrictScalars ℝ)
    have hc := (R.hasFDerivAt.comp_hasDerivAt t (cylinderCutWaveCos_hasDerivAt Q n t)).clm_apply
      (hasDerivAt_const t (u 0))
    have hs := (R.hasFDerivAt.comp_hasDerivAt t (cylinderCutWaveSine_hasDerivAt Q n t)).clm_apply
      (hasDerivAt_const t (v 0))
    have hHom : HasDerivAt (fun s => carrierMeanEntrance Q n (u 0) (v 0) s x)
        (carrierRealMean n V t x) t := by
      simpa only [R,A,V,carrierMeanEntrance,carrierRealMean,ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.coe_comp,Function.comp_apply,ContinuousLinearMap.coe_restrict_scalarsL',
        Function.comp_def,Pi.add_apply,Complex.reCLM_apply,map_zero,zero_add,add_zero]
        using A.hasFDerivAt.comp_hasDerivAt t (hc.add hs)
    have hSource := hasDerivAt_carrierKirchhoff_time t x F₀ L hF₀ hL hFD M N hM hN hFM hDN
    have hOld : HasDerivAt (fun s => carrierRealMean n u s x) (carrierRealMean n v t x) t :=
      A.hasFDerivAt.comp_hasDerivAt t (hu t ht')
    have hGerm : (fun s => carrierRealMean n u s x) =ᶠ[𝓝 t]
        (fun s => carrierMeanEntrance Q n (u 0) (v 0) s x +
          ∫ r in 0..s, ∫ ω, (s-r) * F₀ (r, x + (s-r) • ω) ∂carrierKirchhoffSphere) := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with r hr using hEq r hr x
    rw [← hOld.deriv, hGerm.deriv_eq, deriv_fun_add hHom.differentiableAt hSource.differentiableAt,
      hHom.deriv, add_sub_cancel_left]
    exact hTime
  · intro i
    have he : ‖axis i‖ ≤ 1 := by simp [axis]
    have hSource := hasDerivAt_carrierKirchhoff_space t x (axis i) F₀ L hF₀ hL hFD N hN hDN
    have hPath : HasDerivAt (fun r : ℝ => x + r • axis i) (axis i) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x
    have hLine (w : ℝ → CylinderL2) :
        HasDerivAt (fun r : ℝ => carrierRealMean n w t (x + r • axis i))
          (carrierCutRealMeanGradient n w (t,x) (axis i)) 0 := by
      have hFDeriv : HasFDerivAt (carrierRealMean n w t) (carrierCutRealMeanGradient n w (t,x))
          (x + (0 : ℝ) • axis i) := by
        simpa using hasFDerivAt_carrierRealMean_space n w t x
      simpa only [Function.comp_def] using hFDeriv.comp_hasDerivAt (0 : ℝ) hPath
    have hSpaceEq (r : ℝ) :
        carrierRealMean n u t (x + r • axis i) =
          carrierRealMean n U t (x + r • axis i) +
            ∫ s in 0..t, ∫ ω, (t-s) * F₀ (s, x + r • axis i + (t-s) • ω) ∂carrierKirchhoffSphere :=
      hEq t ht' _
    have hSum := ((hLine U).add hSource).congr_of_eventuallyEq (.of_forall hSpaceEq)
    rw [(hLine u).deriv.symm.trans hSum.deriv, add_sub_cancel_left]
    have hSourceBound := carrierKirchhoff_space_bound ht.le x (axis i) he L hL N hN hDN
    have hMpos : ∀ s ∈ Ι 0 t, 0 ≤ M s := fun s hs => (abs_nonneg _).trans (hFM s (uIoc_subset_uIcc hs) x)
    have hI := intervalIntegrable_iff.mp (hM.intervalIntegrable (μ := volume))
    have hJ := intervalIntegrable_iff.mp (hN.intervalIntegrable (μ := volume))
    refine hSourceBound.trans ?_
    dsimp only [D]
    rw [integral_add hI (hJ.const_mul T), integral_const_mul]
    exact le_add_of_nonneg_left (setIntegral_nonneg measurableSet_uIoc hMpos)

/-- The reopened mean consumer admits a bound on the literal homogeneous
response instead of an absolute L¹ price on its old time-rate zero mode. -/
theorem carrierRealMean_signed_rates_le_of_homogeneous (Q : ℝ) (n : ℕ)
    {t T : ℝ} (ht : |t| < T) (x : Space3) (u v F : ℝ → CylinderL2)
    (hproj : ∀ s ∈ Ioo (-T) T, cylinderCut n (u s) = u s)
    (hu : ∀ s ∈ Ioo (-T) T, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Ioo (-T) T, HasDerivAt v (-cylinderCutWaveFrequencySq Q n (u s) + F s) s)
    (hF : Continuous F) (hu₀ : u 0 = 0)
    (M N : ℝ → ℝ) (hM : ContinuousOn M (uIcc 0 t)) (hN : ContinuousOn N (uIcc 0 t))
    (hFM : ∀ s ∈ uIcc 0 t, ∀ y, |carrierRealMean n F s y| ≤ M s)
    (hDN : ∀ s ∈ uIcc 0 t, ∀ y, ‖carrierCutRealMeanGradient n F (s,y)‖ ≤ N s)
    (A : ℝ) (hTime : |carrierRealMean n (fun s => cylinderCutWaveCos Q n s (v 0)) t x| ≤ A)
    (hSpace : ∀ i : Axis, |carrierCutRealMeanGradient n
      (fun s => cylinderCutWaveSine Q n s (v 0)) (t,x) (axis i)| ≤ A) :
    let D := ∫ s in Ι 0 t, (M s + T * N s)
    |carrierRealMean n v t x| ≤ A + D ∧
      ∀ i : Axis, |carrierCutRealMeanGradient n u (t,x) (axis i)| ≤ A + D := by
  obtain ⟨hV,hU⟩ := carrierRealMean_signed_rates_sub_homogeneous_le Q n ht x u v F
    hproj hu hv hF M N hM hN hFM hDN
  simp only [hu₀,map_zero,zero_add] at hV hU
  constructor
  · refine le_trans ?_ (add_le_add hTime hV)
    simpa only [add_sub_cancel] using abs_add_le (carrierRealMean n (fun s =>
      cylinderCutWaveCos Q n s (v 0)) t x)
      (carrierRealMean n v t x - carrierRealMean n (fun s => cylinderCutWaveCos Q n s (v 0)) t x)
  · intro i
    refine le_trans ?_ (add_le_add (hSpace i) (hU i))
    simpa only [add_sub_cancel] using abs_add_le
      (carrierCutRealMeanGradient n (fun s => cylinderCutWaveSine Q n s (v 0)) (t,x) (axis i))
      (carrierCutRealMeanGradient n u (t,x) (axis i) -
        carrierCutRealMeanGradient n (fun s => cylinderCutWaveSine Q n s (v 0)) (t,x) (axis i))

end QG.Scalar.Geometry.AuxiliaryPrice
