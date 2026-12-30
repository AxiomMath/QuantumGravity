import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialPrimitive
import QG.Scalar.Measurements.Area.Traces.RadialEnergy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth approximation of cap traces with the rim value fixed. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Smooth profiles vanishing near the tip approximate the degree energy and preserve the rim. -/
theorem stationCapDense {B : ℝ} (hB : 0 < B) (n : ℕ)
    {G : ℝ → ℝ} (hG : ∀ s ∈ Icc 0 B, ContDiffAt ℝ 1 G s) (h₀ : G 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∃ d > (0:ℝ), ∀ s < d, g s = 0) ∧ g B = G B ∧
      IntervalIntegrable (Area.Cone.degreeDensity n (G-g)) volume 0 B ∧
      (∫ s in (0:ℝ)..B, Area.Cone.degreeDensity n (G-g) s) < ε := by
  classical
  have hDisjoint : Disjoint (Iic (B/3)) (Ici (2*B/3)) := by
    refine Set.disjoint_left.mpr fun s hs ht => ?_
    linarith only [show s ≤ B/3 from hs,show 2*B/3 ≤ s from ht,hB]
  obtain ⟨η,hη,_,hZero,hOne⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) isClosed_Iic isClosed_Ici hDisjoint
  let a (s : ℝ) := G B * η s
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul hη
  have haZero (s : ℝ) (hs : s ≤ B/3) : a s = 0 := by
    change G B * η s = 0
    rw [(hZero s).mp hs,mul_zero]
  have haRim : a B = G B := by
    change G B * η B = G B
    rw [(hOne B).mp (show 2*B/3 ≤ B by linarith),mul_one]
  let F := G - a
  let f := (Icc (0:ℝ) B).indicator F
  have hF (s : ℝ) (hs : s ∈ Icc 0 B) : ContDiffAt ℝ 1 F s :=
    (hG s hs).sub (ha.contDiffAt.of_le (by simp))
  have hFOn : ContDiffOn ℝ 1 F (Icc 0 B) := fun s hs => (hF s hs).contDiffWithinAt
  have hEq : EqOn f F (Icc 0 B) := fun _ hs => indicator_of_mem hs _
  have hfm : Measurable f := by
    simpa only [f,piecewise_eq_indicator] using hFOn.continuousOn.measurable_piecewise
      (g := (0 : ℝ → ℝ)) continuousOn_const measurableSet_Icc
  have hfAC : AbsolutelyContinuousOnInterval f 0 B := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hB.le]
    exact hFOn.congr hEq
  have hfZero : f 0 = 0 := by
    rw [hEq (left_mem_Icc.mpr hB.le)]
    change G 0 - a 0 = 0
    rw [h₀,haZero 0 (by linarith),sub_zero]
  have hfRim : f B = 0 := by
    rw [hEq (right_mem_Icc.mpr hB.le)]
    change G B - a B = 0
    rw [haRim,sub_self]
  have hFDeriv : ContinuousOn (deriv F) (Icc 0 B) :=
    fun s hs => ((hF s hs).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hfDeriv : IntegrableOn (fun s => (deriv f s)^2) (Ioo 0 B) := by
    refine ((hFDeriv.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun s hs => ?_) measurableSet_Ioo
    have he : f =ᶠ[𝓝 s] F :=
      (isOpen_Ioo.eventually_mem hs).mono fun _ ht => hEq (Ioo_subset_Icc_self ht)
    simp only [he.deriv_eq,Pi.pow_apply]
  have hFinite : (∫⁻ s in Ioo 0 B, ENNReal.ofReal ((deriv f s)^2)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp
      hfDeriv.hasFiniteIntegral
  obtain ⟨q,hq,hSupp,hSmall⟩ := faceRadial_core hB hfm hfAC hfZero hfRim hFinite n hε
  have hqRim : q B = 0 := image_eq_zero_of_notMem_tsupport fun h => (hSupp h).2.false
  have hqTip : (0:ℝ) ∉ tsupport q := fun h => (hSupp h).1.false
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport q).isOpen_compl.mem_nhds hqTip)
  have hqZero (s : ℝ) (hs : s < d) : q s = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hIn : s ∈ ball 0 d := by
      simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (hSupp ht).1] using hs
    exact hBall hIn ht
  let g := a + q
  have hgOff : ∃ e > (0:ℝ), ∀ s < e, g s = 0 := by
    refine ⟨min (B/3) d,lt_min (by linarith) hd,fun s hs => ?_⟩
    change a s + q s = 0
    rw [haZero s (hs.le.trans (min_le_left _ _)),hqZero s (hs.trans_le (min_le_right _ _)),
      zero_add]
  have hgRim : g B = G B := by
    change a B + q B = G B
    rw [haRim,hqRim,add_zero]
  have hError : EqOn (f-q) (G-g) (Ioo 0 B) := by
    intro s hs
    change f s - q s = G s - (a s + q s)
    rw [hEq (Ioo_subset_Icc_self hs)]
    change G s - a s - q s = _
    ring
  have hDensity : EqOn (Area.Cone.degreeDensity n (f-q))
      (Area.Cone.degreeDensity n (G-g)) (Ioo 0 B) := by
    intro s hs
    have he : (f-q) =ᶠ[𝓝 s] (G-g) := hError.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
    rw [Area.Cone.degreeDensity,Area.Cone.degreeDensity,hError hs,he.deriv_eq]
  have hMeas : Measurable (Area.Cone.degreeDensity n (f-q)) :=
    ((measurable_deriv _).pow_const 2).add (measurable_const.mul
      (((hfm.sub hq.continuous.measurable).div measurable_id).pow_const 2))
  have hNonneg (s : ℝ) : 0 ≤ Area.Cone.degreeDensity n (f-q) s := by
    unfold Area.Cone.degreeDensity
    positivity
  have hApprox : (∫⁻ s in Ioo 0 B, ENNReal.ofReal (Area.Cone.degreeDensity n (f-q) s)) <
      ENNReal.ofReal ε := hSmall
  have hInt : IntegrableOn (Area.Cone.degreeDensity n (f-q)) (Ioo 0 B) :=
    ⟨hMeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hNonneg)).mpr
        (hApprox.trans_le le_top)⟩
  refine ⟨g,ha.add hq,hgOff,hgRim,
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hB.le).mpr
      (hInt.congr_fun hDensity measurableSet_Ioo),?_⟩
  rw [intervalIntegral.integral_of_le hB.le,integral_Ioc_eq_integral_Ioo,
    ← setIntegral_congr_fun measurableSet_Ioo hDensity]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hNonneg)]
  exact hApprox

end QG.Scalar.Measurements.Stations
