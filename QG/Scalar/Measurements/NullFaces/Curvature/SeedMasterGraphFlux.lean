import QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
import QG.Scalar.Geometry.Flow.ParameterIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! Flux comparison for a current with nonnegative divergence on an areal triangle. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private continuousOn_unitIntegral_compact from QG.Scalar.Geometry.Flow.ParameterIntegral

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The closed areal triangle between the cut and the tilted graph. -/
def seedMasterGraphTriangle (s R : ℝ) : Set QuotientPoint :=
  {p | p.2 ∈ Icc 0 R ∧ p.1 ∈ Icc 0 (s * (R - p.2))}

private theorem seedMasterGraph_map_mem {s R t r : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc 0 R) : (t * (s * (R - r)),r) ∈ seedMasterGraphTriangle s R := by
  have hg := mul_nonneg hs (sub_nonneg.mpr hr.2)
  exact ⟨hr,mul_nonneg ht.1 hg,(mul_le_mul_of_nonneg_right ht.2 hg).trans_eq (one_mul _)⟩

/-- Integrate the divergence on the rectangle parametrizing the punctured
triangle and let the inner radius tend to zero. -/
private theorem seedMaster_graphFlux_mono {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (E F E₀ F₀ : QuotientPoint → ℝ)
    (hE₀ : ContinuousOn E₀ (seedMasterGraphTriangle s R))
    (hF₀ : ContinuousOn F₀ (seedMasterGraphTriangle s R))
    (hAxis : ∀ u ∈ Icc 0 (s * R), F₀ (u,0) = 0)
    (hMatch : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p)
    (hReg : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 → ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p)
    (hDiv : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 →
      0 ≤ angularSliceDeriv E p + radialSliceDeriv F p) :
    (∫ r in (0 : ℝ)..R, E (0,r)) ≤ ∫ r in (0 : ℝ)..R, E (s * (R - r),r) + s * F (s * (R - r),r) := by
  let g (r : ℝ) := s * (R - r)
  let X (p : QuotientPoint) : QuotientPoint := (p.1 * g p.2,p.2)
  let A (p : QuotientPoint) := E (X p) + s * p.1 * F (X p)
  let B (p : QuotientPoint) := g p.2 * F (X p)
  let cap (r : ℝ) := ∫ t in (0 : ℝ)..1, g r * F₀ (t * g r,r)
  let cut (r : ℝ) := E₀ (0,r)
  let graph (r : ℝ) := E₀ (g r,r) + s * F₀ (g r,r)
  have hg : ContDiff ℝ 1 g := contDiff_const.mul (contDiff_const.sub contDiff_id)
  have hX : ContDiff ℝ 1 X := (contDiff_fst.mul (hg.comp contDiff_snd)).prodMk contDiff_snd
  have hMap {p : QuotientPoint} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 R) :
      X p ∈ seedMasterGraphTriangle s R := seedMasterGraph_map_mem hs.le hp.1 hp.2
  have hContCut : ContinuousOn cut (Icc 0 R) := by
    refine hE₀.comp (continuous_const.prodMk continuous_id).continuousOn fun r hr => ?_
    have h := hMap (p := (0,r)) ⟨⟨le_rfl,zero_le_one⟩,hr⟩
    simpa only [X,zero_mul] using h
  have hContGraph : ContinuousOn graph (Icc 0 R) := by
    have hm (r : ℝ) (hr : r ∈ Icc 0 R) : (g r,r) ∈ seedMasterGraphTriangle s R := by
      simpa only [X,one_mul] using hMap (p := (1,r)) ⟨⟨zero_le_one,le_rfl⟩,hr⟩
    have hc : ContinuousOn (fun r : ℝ => (g r,r)) (Icc 0 R) :=
      (hg.continuous.prodMk continuous_id).continuousOn
    exact (hE₀.comp hc hm).add (continuousOn_const.mul (hF₀.comp hc hm))
  have hContCap : ContinuousOn cap (Icc 0 R) := by
    have hRev : Continuous (fun p : QuotientPoint => X (p.2,p.1)) :=
      hX.continuous.comp (continuous_snd.prodMk continuous_fst)
    refine continuousOn_unitIntegral_compact
      (f := fun p : QuotientPoint => g p.1 * F₀ (X (p.2,p.1))) isCompact_Icc ?_
    exact ((hg.continuous.comp continuous_fst).continuousOn).mul
      (hF₀.comp hRev.continuousOn (fun _ hp => hMap ⟨hp.2,hp.1⟩))
  have hCap₀ : cap 0 = 0 := by
    rw [show cap 0 = ∫ t in (0 : ℝ)..1, g 0 * F₀ (t * g 0,0) from rfl]
    trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have hg₀ : g 0 = s * R := by simp [g]
      rw [hAxis _ ⟨mul_nonneg ht.1 (by rw [hg₀]; positivity),
        (mul_le_mul_of_nonneg_right ht.2 (by rw [hg₀]; positivity)).trans (by rw [one_mul,hg₀])⟩,
        mul_zero]
    · simp
  have hPunctured (δ : ℝ) (hδ : δ ∈ Ioo 0 R) :
      (∫ r in δ..R, cut r) + cap δ ≤ ∫ r in δ..R, graph r := by
    let rect : Set QuotientPoint := Icc (0 : ℝ) 1 ×ˢ Icc δ R
    have hSub {p : QuotientPoint} (hp : p ∈ rect) : X p ∈ seedMasterGraphTriangle s R :=
      hMap ⟨hp.1, hδ.1.le.trans hp.2.1, hp.2.2⟩
    have hRegX {p : QuotientPoint} (hp : p ∈ rect) :=
      hReg (X p) (hSub hp) (hδ.1.trans_le hp.2.1)
    have hA {p : QuotientPoint} (hp : p ∈ rect) : ContDiffAt ℝ 1 A p := by
      obtain ⟨hEd,hFd⟩ := hRegX hp
      exact (hEd.comp p hX.contDiffAt).add
        ((contDiffAt_const.mul contDiffAt_fst).mul (hFd.comp p hX.contDiffAt))
    have hB {p : QuotientPoint} (hp : p ∈ rect) : ContDiffAt ℝ 1 B p :=
      (hg.contDiffAt.comp p contDiffAt_snd).mul ((hRegX hp).2.comp p hX.contDiffAt)
    have hDiff {p : QuotientPoint} (hp : p ∈ rect) :
        fderiv ℝ A p (1,0) + fderiv ℝ B p (0,1) =
          g p.2 * (angularSliceDeriv E (X p) + radialSliceDeriv F (X p)) := by
      have hE := ((hRegX hp).1.differentiableAt one_ne_zero)
      have hF := ((hRegX hp).2.differentiableAt one_ne_zero)
      have ht := (hasDerivAt_id' p.1).mul_const (g p.2)
      have he := (seedUpper_sliceU hE).comp p.1 ht
      have hf := (seedUpper_sliceU hF).comp p.1 ht
      have ha : angularSliceDeriv A p = angularSliceDeriv E (X p) * g p.2 +
          s * F (X p) + s * p.1 * (angularSliceDeriv F (X p) * g p.2) := by
        have h := he.fun_add (((hasDerivAt_id' p.1).const_mul s).fun_mul hf)
        change deriv (fun t => E (t * g p.2,p.2) + s * t * F (t * g p.2,p.2)) p.1 = _
        exact (h.congr_deriv (by simp only [X,Function.comp_apply,one_mul,mul_one]; ring)).deriv
      have hg' : HasDerivAt g (-s) p.2 := by
        simpa only [id,one_mul,mul_neg,mul_one] using
          (((hasDerivAt_id' p.2).const_sub R).const_mul s)
      have hLine : HasDerivAt (fun r => (p.1 * g r,r)) (-s * p.1,1) p.2 :=
        ((hg'.const_mul p.1).prodMk (hasDerivAt_id' p.2)).congr_deriv (by rw [mul_comm p.1])
      have hDirection : fderiv ℝ F (X p) (-s * p.1,1) =
          (-s * p.1) * angularSliceDeriv F (X p) + radialSliceDeriv F (X p) := by
        rw [show ((-s * p.1,1) : QuotientPoint) = (-s * p.1) • ((1,0) : QuotientPoint) + (0,1) by simp,
          map_add,map_smul,smul_eq_mul,← angularSliceDeriv_eq hF,← radialSliceDeriv_eq hF]
      have hb : radialSliceDeriv B p = -s * F (X p) + g p.2 *
          ((-s * p.1) * angularSliceDeriv F (X p) + radialSliceDeriv F (X p)) := by
        change deriv (fun r => g r * F (p.1 * g r,r)) p.2 = _
        have h := hg'.fun_mul (hF.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hLine rfl)
        exact (h.congr_deriv (by rw [hDirection]; rfl)).deriv
      rw [← angularSliceDeriv_eq ((hA hp).differentiableAt one_ne_zero),
        ← radialSliceDeriv_eq ((hB hp).differentiableAt one_ne_zero),ha,hb]
      ring
    have hInt : IntegrableOn (fun p => fderiv ℝ A p (1,0) + fderiv ℝ B p (0,1)) rect := by
      have hContA : ContinuousOn (fun p => fderiv ℝ A p (1,0)) rect := fun _ hp =>
        ((((hA hp).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt).continuousWithinAt
      have hContB : ContinuousOn (fun p => fderiv ℝ B p (0,1)) rect := fun _ hp =>
        ((((hB hp).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt).continuousWithinAt
      exact (hContA.add hContB).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hDivergence := integral_divergence_prod_Icc_of_hasFDerivAt_of_le A B (fderiv ℝ A) (fderiv ℝ B)
      (0,δ) (1,R) ⟨zero_le_one,hδ.2.le⟩
      (fun _ hp => (hA (by rw [Icc_prod_eq] at hp; exact hp)).continuousAt.continuousWithinAt)
      (fun _ hp => (hB (by rw [Icc_prod_eq] at hp; exact hp)).continuousAt.continuousWithinAt)
      (fun _ hp => ((hA ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩).differentiableAt one_ne_zero).hasFDerivAt)
      (fun _ hp => ((hB ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩).differentiableAt one_ne_zero).hasFDerivAt)
      (by rw [Icc_prod_eq]; exact hInt)
    have hNonneg : 0 ≤ ∫ p in Icc ((0,δ) : QuotientPoint) (1,R),
        fderiv ℝ A p (1,0) + fderiv ℝ B p (0,1) := by
      rw [Icc_prod_eq]
      apply setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
      intro p hp
      rw [hDiff hp]
      exact mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hp.2.2))
        (hDiv (X p) (hSub hp) (hδ.1.trans_le hp.2.1))
    have hTop : (∫ t in (0 : ℝ)..1, B (t,R)) = 0 := by simp [B,g]
    have hBottom : (∫ t in (0 : ℝ)..1, B (t,δ)) = cap δ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      change g δ * F (X (t,δ)) = g δ * F₀ (X (t,δ))
      rw [(hMatch _ (hSub (p := (t,δ)) ⟨ht,le_rfl,hδ.2.le⟩) hδ.1).2]
    have hLeft : (∫ r in δ..R, A (0,r)) = ∫ r in δ..R, cut r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hδ.2.le]
      intro r hr
      have he := (hMatch _ (hSub (p := (0,r)) ⟨⟨le_rfl,zero_le_one⟩,hr⟩) (hδ.1.trans_le hr.1)).1
      simpa only [A,X,cut,zero_mul,mul_zero,add_zero] using he.symm
    have hRight : (∫ r in δ..R, A (1,r)) = ∫ r in δ..R, graph r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hδ.2.le]
      intro r hr
      obtain ⟨he,hf⟩ := hMatch _ (hSub (p := (1,r)) ⟨⟨zero_le_one,le_rfl⟩,hr⟩) (hδ.1.trans_le hr.1)
      simpa only [A,X,graph,one_mul,mul_one] using (congrArg₂ (fun a b : ℝ => a + s * b) he hf).symm
    rw [hDivergence] at hNonneg
    change 0 ≤ ((∫ t in (0 : ℝ)..1, B (t,R)) - ∫ t in (0 : ℝ)..1, B (t,δ)) +
      (∫ r in δ..R, A (1,r)) - ∫ r in δ..R, A (0,r) at hNonneg
    rw [hTop,hBottom,hLeft,hRight] at hNonneg
    linarith only [hNonneg]
  have hAt : Icc (0 : ℝ) R ∈ 𝓝[>] 0 :=
    mem_of_superset (Ioo_mem_nhdsGT hR) Ioo_subset_Icc_self
  have hCutPrim := intervalIntegral.continuousOn_primitive_interval_left
    (show IntegrableOn cut (uIcc 0 R) by rw [uIcc_of_le hR.le]; exact hContCut.integrableOn_compact isCompact_Icc)
  have hGraphPrim := intervalIntegral.continuousOn_primitive_interval_left
    (show IntegrableOn graph (uIcc 0 R) by rw [uIcc_of_le hR.le]; exact hContGraph.integrableOn_compact isCompact_Icc)
  rw [uIcc_of_le hR.le] at hCutPrim hGraphPrim
  have hδCut := (hCutPrim 0 ⟨le_rfl,hR.le⟩).mono_left (nhdsWithin_le_of_mem hAt)
  have hδGraph := (hGraphPrim 0 ⟨le_rfl,hR.le⟩).mono_left (nhdsWithin_le_of_mem hAt)
  have hδCap := (hContCap 0 ⟨le_rfl,hR.le⟩).mono_left (nhdsWithin_le_of_mem hAt)
  have hLimit := le_of_tendsto_of_tendsto (hδCut.add hδCap) hδGraph
    (Filter.mem_of_superset (Ioo_mem_nhdsGT hR) hPunctured)
  change (∫ r in (0 : ℝ)..R, cut r) + cap 0 ≤ ∫ r in (0 : ℝ)..R, graph r at hLimit
  rw [hCap₀,add_zero] at hLimit
  have hLeft : (∫ r in (0 : ℝ)..R, cut r) = ∫ r in (0 : ℝ)..R, E (0,r) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun r hr => ?_
    rw [uIoc_of_le hR.le] at hr
    have h := hMatch _ (hMap (p := (0,r)) ⟨⟨le_rfl,zero_le_one⟩,hr.1.le,hr.2⟩) hr.1
    simpa only [X,cut,zero_mul] using h.1
  have hRight : (∫ r in (0 : ℝ)..R, graph r) =
      ∫ r in (0 : ℝ)..R, E (g r,r) + s * F (g r,r) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun r hr => ?_
    rw [uIoc_of_le hR.le] at hr
    obtain ⟨he,hf⟩ := hMatch _ (hMap (p := (1,r)) ⟨⟨zero_le_one,le_rfl⟩,hr.1.le,hr.2⟩) hr.1
    simpa only [graph,X,one_mul] using congrArg₂ (fun a b : ℝ => a + s * b) he hf
  rwa [hLeft,hRight] at hLimit

end QG.Scalar.Laboratory
