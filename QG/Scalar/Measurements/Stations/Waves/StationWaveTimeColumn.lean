import QG.Scalar.Measurements.Stations.Waves.StationWaveSignal

/-! The time Fourier column of the loaded station wave. -/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationWaveTimeColumn (l : ℝ) (ψ : ℝ → ℝ) (W : ℝ × ℝ → ℝ)
    (n : ℤ) (r : ℝ) : ℂ :=
  ∫ s in (0:ℝ)..l, ((ψ s * W (s,r) : ℝ) : ℂ) *
    ((Real.sqrt l)⁻¹ • (fourier n (s : AddCircle l) : ℂ))

theorem stationWaveTimeColumn_pair {b l : ℝ} (hl : 0 < l) (hb : l < b)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {W : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) b))
    (n : ℤ) {f : ℝ → ℂ} (hf : Continuous f) (hs : tsupport f ⊆ Ioo 0 b) :
    ContinuousOn (stationWaveTimeColumn l ψ W n) (Icc 0 b) ∧
    stationWaveSignal l (fun z => ψ z.1) W n f =
      ∫ r in Ioc (0:ℝ) b, stationWaveTimeColumn l ψ W n r * f r := by
  let g (s : ℝ) : ℂ := (Real.sqrt l)⁻¹ • (fourier n (s : AddCircle l) : ℂ)
  let G (p : ℝ × ℝ) : ℂ := ((ψ p.1 * W p : ℝ) : ℂ) * g p.1
  have hg : Continuous g :=
    ((map_continuous (fourier n)).comp (AddCircle.continuous_mk' l)).const_smul (Real.sqrt l)⁻¹
  have hG : ContinuousOn G (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) b) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((hψ.comp continuous_fst).continuousOn.mul hW)).mul
      (hg.comp continuous_fst).continuousOn
  constructor
  · let c (s : ℝ) : ℝ := projIcc 0 l hl.le s
    have hc : Continuous c := (LipschitzWith.projIcc hl.le).continuous.subtype_val
    have hclamp : Continuous (Function.uncurry (fun (r : Icc (0:ℝ) b) s => G (c s,r))) :=
      hG.comp_continuous ((hc.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)) (fun p => ⟨(projIcc _ _ hl.le p.2).2,p.1.2⟩)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hclamp 0 l).congr ?_
    intro r
    apply intervalIntegral.integral_congr
    intro s hsl
    change G (c s,↑r) = G (s,↑r)
    rw [uIcc_of_le hl.le] at hsl
    simp only [c, projIcc_of_mem _ hsl]
  · have hb₀ : 0 ≤ b := (hl.trans hb).le
    let F (s r : ℝ) : ℂ := G (s,r) * f r
    have hF : IntegrableOn F.uncurry (uIoc 0 l ×ˢ uIoc 0 b) := by
      rw [uIoc_of_le hl.le, uIoc_of_le hb₀]
      exact ((hG.mul (hf.comp continuous_snd).continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hfzero (r : ℝ) (hr : r ∉ Ioc 0 b) : f r = 0 := by
      by_contra h
      exact hr (Ioo_subset_Ioc_self (hs (subset_tsupport f h)))
    calc
      stationWaveSignal l (fun z => ψ z.1) W n f =
          ∫ s in (0:ℝ)..l, ∫ r in (0:ℝ)..b, F s r := by
        unfold stationWaveSignal
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only
        rw [intervalIntegral.integral_of_le hb₀]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 b)
          (fun r hr => by simp [hfzero r hr])]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        simp [stationWaveLoad, hr.1, F, G, g, smul_eq_mul, mul_assoc]
      _ = ∫ r in (0:ℝ)..b, ∫ s in (0:ℝ)..l, F s r :=
        intervalIntegral_intervalIntegral_swap hF
      _ = ∫ r in Ioc (0:ℝ) b, stationWaveTimeColumn l ψ W n r * f r := by
        rw [intervalIntegral.integral_of_le hb₀]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r _
        change (∫ s in (0:ℝ)..l, G (s,r) * f r) = (∫ s in (0:ℝ)..l, G (s,r)) * f r
        rw [intervalIntegral.integral_mul_const]

end QG.Scalar.Measurements.Stations
