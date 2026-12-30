import QG.Scalar.Measurements.Area.Modular.AreaRadialScalarProbe
import QG.Scalar.Measurements.Area.Modular.AreaFlux
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Radial orthogonality for the physical whole-cone inverse on the ordinary carrier. -/

noncomputable section
open Filter MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff ComplexConjugate Topology

namespace QG.Scalar.Laboratory

open private polar_complex from QG.Scalar.Measurements.Area.Modular.AreaFlux

private def radialScalarTest (f : ℝ → ℝ) (k : Space3) : Fibre :=
  Sum.elim (fun _ => 0) (fun _ => (f ‖k‖ : ℂ))

private theorem radialScalarTest_annular {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    Annular (radialScalarTest f) := by
  let K := insert (1 : ℝ) (tsupport f)
  have hK : IsCompact K := hc.insert 1
  have hKpos : K ⊆ Ioi 0 := insert_subset (by norm_num) hs
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn (by simp [K]) continuous_id.continuousOn
  obtain ⟨b,hb,hmax⟩ := hK.exists_isMaxOn (by simp [K]) continuous_id.continuousOn
  have ha' : 0 < a := hKpos ha
  have hab : a < b + 1 := (hmin hb).trans_lt (lt_add_one b)
  have hZero (k : Space3) (hk : ‖k‖ ∉ Icc a (b+1)) : radialScalarTest f k = 0 := by
    have h : f ‖k‖ = 0 := image_eq_zero_of_notMem_tsupport fun hs' =>
      hk ⟨hmin (mem_insert_of_mem _ hs'), (hmax (mem_insert_of_mem _ hs')).trans (le_add_of_nonneg_right zero_le_one)⟩
    funext i
    cases i <;> simp [radialScalarTest,h]
  have hSmooth : ContDiff ℝ ∞ fun k : Space3 => (f ‖k‖ : ℂ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds (a := a)
        (show ‖(0 : Space3)‖ < a by simpa using ha'))] with x hx
      have hx' : x ∈ {u : Space3 | ‖u‖ < a} := hx
      have h := congrFun (hZero x (fun h => (not_le_of_gt hx') h.1)) sc
      exact h
    · exact (Complex.ofRealCLM.contDiff.comp_contDiffAt k
        (hf.contDiffAt.comp k (contDiffAt_norm ℝ hk)))
  have hCompact : HasCompactSupport (fun k : Space3 => (f ‖k‖ : ℂ)) := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0 : Space3) (b+1)) Metric.isClosed_closedBall
    intro k hk
    have hout : ‖k‖ ∉ Icc a (b+1) := by
      intro h
      exact hk (by simpa only [Metric.mem_closedBall,dist_zero_right] using h.2)
    exact congrFun (hZero k hout) sc
  have hAmplitude : Amplitude (radialScalarTest f) := by
    refine ⟨fun i => ?_, ae_of_all _ fun k => ?_⟩
    · cases i with
      | inl j => exact MemLp.zero
      | inr j => exact hSmooth.continuous.memLp_of_hasCompactSupport hCompact
    · simp [Screen,radialScalarTest,tt]
  refine ⟨hAmplitude, fun i m => ?_, a,b+1,ha',hab,hZero⟩
  cases i with
  | inl j => exact contDiff_const
  | inr j => exact hSmooth.of_le (by simp)

private theorem radialScalarTest_pair {f : ℝ → ℝ} {y : Amp} (hy : Amplitude y)
    (hf : Annular (radialScalarTest f)) :
    pairAmp (radialScalarTest f) y =
      ∫ r in Ioi (0 : ℝ), f r • ((r : ℂ)^2 * ∫ n : Angle, y (r • n.val) sc ∂solid) := by
  have hPair : Integrable (fun k => conj ((f ‖k‖ : ℝ) : ℂ) * y k sc) :=
    ((hf.1.1 sc).star.integrable_mul (hy.1 sc))
  simp only [pairAmp, Fintype.sum_sum_type, radialScalarTest, Sum.elim_inl, map_zero,
    zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_unique, Sum.elim_inr]
  change (∫ k, conj ((f ‖k‖ : ℝ) : ℂ) * y k sc) = _
  rw [polar_complex hPair]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hN (n : Angle) : ‖r • n.val‖ = r := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp n.property,Real.norm_of_nonneg (le_of_lt hr),mul_one]
  simp_rw [hN,Complex.conj_ofReal,integral_const_mul,Complex.real_smul]
  ring

private theorem polarMean_integrable {u : Space3 → ℂ} (hu : Integrable u) :
    IntegrableOn (fun r : ℝ => (r : ℂ)^2 * ∫ n : Angle, u (r • n.val) ∂solid) (Ioi 0) := by
  have hm := MeasurePreserving.symm (homeomorphUnitSphereProd Space3).toMeasurableEquiv
    (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
  rw [hd] at hm
  let F := fun z : Angle × Ioi (0 : ℝ) => u (z.2.val • z.1.val)
  have hsub := (integrableOn_iff_comap_subtypeVal
    (measurableSet_singleton (0 : Space3)).compl).mp hu.integrableOn
  have hi : Integrable F (solid.prod (Measure.volumeIoiPow 2)) :=
    (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := u ∘ Subtype.val)).mpr hsub
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have h := hi.integral_prod_right
  change Integrable (fun r : Ioi (0 : ℝ) => ∫ n : Angle, u (r.val • n.val) ∂solid)
    (Measure.volumeIoiPow 2) at h
  unfold Measure.volumeIoiPow at h
  have hw : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val^2)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const 2)
  have h' := (integrable_withDensity_iff_integrable_smul' hw (by simp)).mp h
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
  convert h' using 1
  funext r
  simp [Complex.real_smul,ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem polarMean_locallyIntegrable {u : Space3 → ℂ} (hu : MemLp u 2 volume) :
    LocallyIntegrableOn (fun r : ℝ => (r : ℂ)^2 * ∫ n : Angle, u (r • n.val) ∂solid) (Ioi 0) := by
  intro r hr
  let R := r + 1
  let S := Metric.closedBall (0 : Space3) R
  let v := S.indicator u
  have hμ : IsFiniteMeasure ((volume : Measure Space3).restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (measure_closedBall_lt_top (x := (0 : Space3)) (r := R))⟩
  have hv : Integrable v := (integrable_indicator_iff measurableSet_closedBall).mpr
    ((hu.restrict S).integrable (by norm_num))
  have hI := (polarMean_integrable hv).mono_set (Ioo_subset_Ioi_self : Ioo 0 R ⊆ Ioi 0)
  refine ⟨Ioo 0 R,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr (lt_add_one r)),?_⟩
  apply hI.congr_fun _ measurableSet_Ioo
  intro t ht
  change (t : ℂ)^2 * (∫ n : Angle, v (t • n.val) ∂solid) = _
  apply congrArg ((t : ℂ)^2 * ·)
  apply integral_congr_ae
  refine ae_of_all _ fun n => ?_
  apply indicator_of_mem
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,mem_sphere_zero_iff_norm.mp n.property,
    Real.norm_of_nonneg ht.1.le,mul_one]
  exact ht.2.le

/-- A smooth interval profile with vanishing scalar monopole row is
orthogonal to every radial pure scalar amplitude on the physical carrier. -/
theorem radialScalarFlatCone_pair_zero_of_amplitude {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : QG.Canonical.Null.FlatInverse e H I) {Y : Profile}
    (hY : smoothList Y I.range) (h0 : Y scalarMonopoleMode = 0)
    {z : Amp} (hz : Amplitude z) (hTT : ∀ k i j, z k (tt i j) = 0)
    (hRadial : ∀ v w : Space3, ‖v‖ = ‖w‖ → z v sc = z w sc) :
    pairAmp z (B.test Y) = 0 := by
  let y := B.test Y
  have hy : Amplitude y := (B.finite Y hY).1
  let A (r : ℝ) := (r : ℂ)^2 * ∫ n : Angle, y (r • n.val) sc ∂solid
  have hA : ∀ᵐ r ∂volume, r ∈ Ioi (0 : ℝ) → A r = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (polarMean_locallyIntegrable (hy.1 sc))
    intro f hf hc hs
    have hfA := radialScalarTest_annular hf hc hs
    have h := radialScalarFlatCone_pair_zero B hY h0 hfA (fun _ _ _ => rfl)
      (fun v w hvw => by simp only [radialScalarTest,hvw])
    rw [radialScalarTest_pair hy hfA] at h
    rw [← h, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine ae_of_all _ fun r => ?_
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr]
    · have hf0 : f r = 0 := image_eq_zero_of_notMem_tsupport fun h => hr (hs h)
      rw [indicator_of_notMem hr]
      change f r • A r = 0
      rw [hf0,zero_smul]
  have hPair : Integrable (fun k => conj (z k sc) * y k sc) :=
    (hz.1 sc).star.integrable_mul (hy.1 sc)
  have hTensor (k : Space3) (ij : Axis × Axis) : z k (Sum.inl ij) = 0 := hTT _ _ _
  simp only [pairAmp,Fintype.sum_sum_type,hTensor,map_zero,zero_mul,Finset.sum_const_zero,
    zero_add,Fintype.sum_unique]
  change (∫ k, conj (z k sc) * y k sc) = 0
  rw [polar_complex hPair]
  apply setIntegral_eq_zero_of_ae_eq_zero
  filter_upwards [hA] with r hAr
  intro hr
  have hN (n : Angle) : ‖r • n.val‖ = r := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp n.property,Real.norm_of_nonneg (le_of_lt hr),mul_one]
  have he (n : Angle) : z (r • n.val) sc = z (r • axis 0) sc := by
    apply hRadial
    rw [hN,norm_smul,Real.norm_of_nonneg (le_of_lt hr)]
    simp [axis]
  simp only [he,integral_const_mul]
  change (r : ℂ)^2 * (conj (z (r • axis 0) sc) * _) = 0
  rw [mul_left_comm, show (r : ℂ)^2 * (∫ n : Angle, y (r • n.val) sc ∂solid) = A r from rfl,
    hAr hr,mul_zero]

end QG.Scalar.Laboratory
