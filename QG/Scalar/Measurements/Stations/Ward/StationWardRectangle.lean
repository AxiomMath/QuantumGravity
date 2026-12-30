import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integration of the Ward divergence bound down to the continuous axis. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

theorem stationWardRectangle {a l d : ℝ} (ha : a < l) (hd : 0 < d)
    (E F E₀ F₀ G : ℝ × ℝ → ℝ)
    (hE : ContinuousOn E₀ (Icc a l ×ˢ Icc 0 d))
    (hF : ContinuousOn F₀ (Icc a l ×ˢ Icc 0 d))
    (hG : ContinuousOn G (Icc a l ×ˢ Icc 0 d))
    (axis : ∀ t ∈ Icc a l, F₀ (t,0) = 0)
    (rim : ∀ t ∈ Icc a l, F₀ (t,d) = 0)
    (rep : ∀ p ∈ Icc a l ×ˢ Icc 0 d, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p)
    (reg : ∀ p ∈ Icc a l ×ˢ Icc 0 d, 0 < p.2 →
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p)
    (bound : ∀ p ∈ Icc a l ×ˢ Icc 0 d, 0 < p.2 →
      G p ≤ angularSliceDeriv E p + radialSliceDeriv F p) :
    (∫ r in (0:ℝ)..d, E₀ (a,r)) + (∫ t in a..l, ∫ r in (0:ℝ)..d, G (t,r)) ≤
      ∫ r in (0:ℝ)..d, E₀ (l,r) := by
  let cap (r : ℝ) := ∫ t in a..l, F₀ (t,r)
  let error (r : ℝ) := ∫ t in a..l, G (t,r)
  have hTime {J : ℝ × ℝ → ℝ} (hJ : ContinuousOn J (Icc a l ×ˢ Icc 0 d)) :
      ContinuousOn (fun r => ∫ t in a..l, J (t,r)) (Icc 0 d) := by
    simp only [intervalIntegral.integral_of_le ha.le]
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hJ.norm
    refine continuousOn_of_dominated (bound := fun _ => K) ?_ ?_ (integrable_const K) ?_
    · intro r hr
      have hSlice : ContinuousOn (fun t => J (t,r)) (Icc a l) :=
        hJ.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hr⟩)
      simpa only [uIoc_of_le ha.le] using
        (hSlice.intervalIntegrable_of_Icc ha.le).aestronglyMeasurable
    · intro r hr
      exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        hK ⟨(t,r), ⟨Ioc_subset_Icc_self ht,hr⟩, rfl⟩
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        hJ.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hr => ⟨Ioc_subset_Icc_self ht,hr⟩)
  have hEEdge (t : ℝ) (ht : t ∈ Icc a l) : ContinuousOn (fun r => E₀ (t,r)) (Icc 0 d) :=
    hE.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨ht, hr⟩)
  have hIntG {δ : ℝ} (hδ : δ ∈ Icc 0 d) : IntegrableOn G (Icc a l ×ˢ Icc δ d) :=
    (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl (Icc_subset_Icc_left hδ.1))
  have hSwapG {δ : ℝ} (hδ : δ ∈ Icc 0 d) :
      (∫ t in a..l, ∫ r in δ..d, G (t,r)) = ∫ r in δ..d, error r := by
    apply intervalIntegral_intervalIntegral_swap
    rw [uIoc_of_le ha.le, uIoc_of_le hδ.2]
    exact (hIntG hδ).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hProdG {δ : ℝ} (hδ : δ ∈ Icc 0 d) :
      (∫ p in Icc a l ×ˢ Icc δ d, G p) = ∫ r in δ..d, error r := by
    have hInt := hIntG hδ
    rw [Measure.volume_eq_prod ℝ ℝ] at hInt ⊢
    refine (setIntegral_prod G hInt).trans ?_
    simpa only [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le hδ.2,
      integral_Icc_eq_integral_Ioc] using hSwapG hδ
  have hPunctured (δ : ℝ) (hδ : δ ∈ Ioo 0 d) :
      (∫ r in δ..d, E₀ (a,r)) + (∫ r in δ..d, error r) + cap δ ≤
        ∫ r in δ..d, E₀ (l,r) := by
    let rect := Icc a l ×ˢ Icc δ d
    have hSub : rect ⊆ Icc a l ×ˢ Icc 0 d :=
      prod_mono Subset.rfl (Icc_subset_Icc_left hδ.1.le)
    have hPos {p : ℝ × ℝ} (hp : p ∈ rect) : 0 < p.2 := hδ.1.trans_le hp.2.1
    have hReg {p : ℝ × ℝ} (hp : p ∈ rect) := reg p (hSub hp) (hPos hp)
    have hContDeriv {J : ℝ × ℝ → ℝ} (hJ : ∀ p ∈ rect, ContDiffAt ℝ 1 J p)
        (v : ℝ × ℝ) : ContinuousOn (fun p => fderiv ℝ J p v) rect := fun p hp =>
      ((((hJ p hp).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const).continuousAt).continuousWithinAt
    have hDInt : IntegrableOn (fun p => fderiv ℝ E p (1,0) + fderiv ℝ F p (0,1)) rect :=
      ((hContDeriv (fun _ hp => (hReg hp).1) (1,0)).add
        (hContDeriv (fun _ hp => (hReg hp).2) (0,1))).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
    have hDiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le E F (fderiv ℝ E)
      (fderiv ℝ F) (a,δ) (l,d) ⟨ha.le, hδ.2.le⟩
      (fun p hp => (hReg (p := p) (by rwa [Icc_prod_eq] at hp)).1.continuousAt.continuousWithinAt)
      (fun p hp => (hReg (p := p) (by rwa [Icc_prod_eq] at hp)).2.continuousAt.continuousWithinAt)
      (fun _ hp => ((hReg ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩).1.differentiableAt
        one_ne_zero).hasFDerivAt)
      (fun _ hp => ((hReg ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩).2.differentiableAt
        one_ne_zero).hasFDerivAt)
      (by rw [Icc_prod_eq]; exact hDInt)
    rw [Icc_prod_eq] at hDiv
    have hCompare :
        (∫ p in rect, G p) ≤ ∫ p in rect, fderiv ℝ E p (1,0) + fderiv ℝ F p (0,1) := by
      refine setIntegral_mono_on (hIntG ⟨hδ.1.le,hδ.2.le⟩) hDInt
        (measurableSet_Icc.prod measurableSet_Icc) fun p hp => ?_
      rw [← angularSliceDeriv_eq ((hReg hp).1.differentiableAt one_ne_zero),
        ← radialSliceDeriv_eq ((hReg hp).2.differentiableAt one_ne_zero)]
      exact bound p (hSub hp) (hPos hp)
    have hTop : (∫ t in a..l, F (t,d)) = 0 := by
      calc
        _ = ∫ _ in a..l, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le ha.le]
          intro t ht
          exact (rep (t,d) ⟨ht,hd.le,le_rfl⟩ hd).2.symm.trans (rim t ht)
        _ = _ := by simp
    have hBottom : (∫ t in a..l, F (t,δ)) = cap δ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha.le]
      intro t ht
      exact (rep (t,δ) ⟨ht,hδ.1.le,hδ.2.le⟩ hδ.1).2.symm
    have hEdge (t : ℝ) (ht : t ∈ Icc a l) :
        (∫ r in δ..d, E (t,r)) = ∫ r in δ..d, E₀ (t,r) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hδ.2.le]
      intro r hr
      exact (rep (t,r) (hSub ⟨ht,hr⟩) (hPos ⟨ht,hr⟩)).1.symm
    rw [hDiv, hProdG ⟨hδ.1.le,hδ.2.le⟩] at hCompare
    change (∫ r in δ..d, error r) ≤
      (((∫ t in a..l, F (t,d)) - ∫ t in a..l, F (t,δ)) + ∫ r in δ..d, E (l,r)) -
        ∫ r in δ..d, E (a,r) at hCompare
    rw [hTop, hBottom, hEdge l ⟨ha.le,le_rfl⟩, hEdge a ⟨le_rfl,ha.le⟩] at hCompare
    linarith only [hCompare]
  have hAt : Icc (0:ℝ) d ∈ 𝓝[>] 0 :=
    mem_of_superset (Ioo_mem_nhdsGT hd) Ioo_subset_Icc_self
  have hPrimitive {J : ℝ → ℝ} (hJ : ContinuousOn J (Icc 0 d)) :
      Tendsto (fun δ => ∫ r in δ..d, J r) (𝓝[>] 0) (𝓝 (∫ r in (0:ℝ)..d, J r)) := by
    have hInt : IntegrableOn J (uIcc 0 d) := by
      rw [uIcc_of_le hd.le]
      exact hJ.integrableOn_compact isCompact_Icc
    have hCont := intervalIntegral.continuousOn_primitive_interval_left hInt
    rw [uIcc_of_le hd.le] at hCont
    exact (hCont 0 ⟨le_rfl,hd.le⟩).mono_left (nhdsWithin_le_of_mem hAt)
  have hCap : Tendsto cap (𝓝[>] 0) (𝓝 (cap 0)) :=
    (hTime hF 0 ⟨le_rfl,hd.le⟩).mono_left (nhdsWithin_le_of_mem hAt)
  have hCap₀ : cap 0 = 0 := by
    calc
      _ = ∫ _ in a..l, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ha.le]
        exact axis
      _ = _ := by simp
  have hLimit := le_of_tendsto_of_tendsto
    (((hPrimitive (hEEdge a ⟨le_rfl,ha.le⟩)).add (hPrimitive (hTime hG))).add hCap)
    (hPrimitive (hEEdge l ⟨ha.le,le_rfl⟩))
    (mem_of_superset (Ioo_mem_nhdsGT hd) hPunctured)
  rw [hCap₀, add_zero, ← hSwapG ⟨le_rfl,hd.le⟩] at hLimit
  exact hLimit

end QG.Scalar.Measurements.Stations
