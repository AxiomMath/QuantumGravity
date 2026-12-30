import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond
import QG.Scalar.Measurements.NullFaces.Charts.FacePolarDeterminant
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

/-! The four dimensionless determinant margins from the original signed
incoming Bondi fields and small scale-weighted scalar derivatives. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1500000

open private faceSignedArealAverage_eq faceSignedArealAverage_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceSignedChartJet

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b τ : ℝ} {z : Label}

structure FacePolarCutMargins (D : QG.Canonical.Null.Diamond e b z) (v r : ℝ) : Prop where
  mixed : |D.k (0,r) - 1| ≤ 1/8
  lapse : |v - 1| ≤ 1/8
  scalar : |c.gamma / 4 * v * r^2 * (φr D r)^2 -
    c.gamma / 2 * r^2 * φr D r * φu D r| ≤ 1/2
  transverse : c.gamma * (r * φu D r)^2 ≤ 24

theorem FacePolarCutMargins.det {D : QG.Canonical.Null.Diamond e b z} {v r : ℝ}
    (h : FacePolarCutMargins D v r) (hv : v = D.V (0,r)/r) (hr : 0 < r)
    (j : ModeIndex) (hj : 2 ≤ j.degree) :
    (polarA c (angular j))^4*r^2/4 ≤ (polarM D (angular j) r).det ∧
      (polarM D (angular j) r).det ≤ 4*(polarA c (angular j))^4*r^2 := by
  subst v
  exact facePolarDeterminant_bounds D hr h.mixed h.lapse h.scalar h.transverse j hj

/-- The whole marked face satisfies the margins with a lapse quotient
that extends jointly through the signed vertex. -/
def FacePolarCertified (D : QG.Canonical.Null.Diamond e b z) : Prop :=
  ∃ v : QuotientPoint → ℝ, ContDiffAt ℝ 3 v (0,0) ∧ v (0,0) = 1 ∧
    (∀ᶠ a in 𝓝 ((0,0) : QuotientPoint), D.V a = a.2 * v a) ∧
    ∀ r ∈ Icc 0 D.rim, D.V (0,r) = r * v (0,r) ∧ FacePolarCutMargins D (v (0,r)) r

theorem FacePolarCertified.det {D : QG.Canonical.Null.Diamond e b z} (h : FacePolarCertified D)
    {r : ℝ} (hr : r ∈ Ioc 0 D.rim) (j : ModeIndex) (hj : 2 ≤ j.degree) :
    (polarA c (angular j))^4*r^2/4 ≤ (polarM D (angular j) r).det ∧
      (polarM D (angular j) r).det ≤ 4*(polarA c (angular j))^4*r^2 := by
  obtain ⟨v,_,_,_,hV⟩ := h
  obtain ⟨hEq,hM⟩ := hV r (Ioc_subset_Icc_self hr)
  apply hM.det _ hr.1 j hj
  rw [hEq]
  field_simp [hr.1.ne']

private theorem polarCertified_of_raw {E : SeedDiamondRawInputs e z τ b}
    {χ : Test} {p : Param} {hχ : Completion χ} {hz : Seed c χ p z}
    {v : QuotientPoint → ℝ}
    (hv : ContDiffOn ℝ 3 v (E.U ×ˢ E.S))
    (hFactor : ∀ a ∈ E.U ×ˢ E.S, (E.realize hχ hz).V a = a.2 * v a)
    (hZero : v (0,0) = 1)
    (hMargins : ∀ r ∈ Icc 0 E.rim, FacePolarCutMargins (E.realize hχ hz) (v (0,r)) r) :
    FacePolarCertified (E.realize hχ hz) := by
  have hAt : ((0,0) : QuotientPoint) ∈ E.U ×ˢ E.S :=
    ⟨E.zero_u,E.arc ⟨le_rfl,E.rim_pos.le⟩⟩
  have hNear := (E.open_u.prod E.open_s).mem_nhds hAt
  exact ⟨v,hv.contDiffAt hNear,hZero,mem_of_superset hNear hFactor,
    fun r hr => ⟨hFactor (0,r) ⟨E.zero_u,E.arc hr⟩,hMargins r hr⟩⟩

theorem SeedDiamondRawInputs.polarMargins (E : SeedDiamondRawInputs e z τ b)
    {χ : Test} {p : Param} (hχ : Completion χ) (hz : Seed c χ p z)
    (hK : ∀ r ∈ Icc 0 E.rim, |E.fields.k (0,r) - 1| ≤ 1/8)
    (hScalar : ∀ r ∈ Icc 0 E.rim,
      let D := E.realize hχ hz
      c.gamma * (r * φr D r)^2 ≤ 1 ∧
      |c.gamma / 2 * (r * φr D r) * (r * φu D r)| ≤ 1/8 ∧
      c.gamma * (r * φu D r)^2 ≤ 24) :
    let D := E.realize hχ hz
    ∃ v : QuotientPoint → ℝ,
      ContDiffOn ℝ 3 v (E.U ×ˢ E.S) ∧
      (∀ a ∈ E.U ×ˢ E.S, D.V a = a.2 * v a) ∧
      v (0,0) = 1 ∧ ∀ r ∈ Icc 0 D.rim, FacePolarCutMargins D (v (0,r)) r := by
  intro D
  have hS₀ : (0 : ℝ) ∈ E.S := E.arc ⟨le_rfl,E.rim_pos.le⟩
  have hSmooth : ContDiffOn ℝ 4 (fun a : QuotientPoint => ((0 : ℝ),D.V a)) (E.U ×ˢ E.S) :=
    contDiffOn_const.prodMk (E.fields.smooth.2.1.of_le (by simp))
  obtain ⟨v,hv,hFactor⟩ := faceWardChartRadius_factor E.open_u E.open_s E.convex_s hS₀
    hSmooth (fun u hu => (E.fields.vertex u hu).2.2.2.2)
  have hV₀ : D.V (0,0) = 0 := (E.fields.vertex 0 E.zero_u).2.2.2.2
  have hVC : ContinuousOn (fun r : ℝ => D.V (0,r)) E.S :=
    E.fields.smooth.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨E.zero_u,hr⟩)
  have hKC : ContinuousOn (fun r : ℝ => D.k (0,r)) E.S :=
    E.fields.smooth.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨E.zero_u,hr⟩)
  have hLine (r : ℝ) (hr : r ∈ Ioc 0 E.rim) :
      v (0,r) = faceSignedArealAverage (fun s => D.k (0,s)) r := by
    have hSub : Icc 0 r ⊆ E.S := (Icc_subset_Icc_right hr.2).trans E.arc
    rw [faceSignedArealAverage_eq hr.1 hV₀ (hVC.mono hSub) (hKC.mono hSub)
      (fun s hs => E.fields.radialEinstein (0,s)
        ⟨E.zero_u,hSub (Ioo_subset_Icc_self hs)⟩ hs.1)]
    have h := hFactor (0,r) ⟨E.zero_u,hSub ⟨hr.1.le,le_rfl⟩⟩
    change D.V (0,r) = r * v (0,r) at h
    rw [h]
    field_simp [hr.1.ne']
  have hMean : ContinuousOn (faceSignedArealAverage (fun s => D.k (0,s))) E.S :=
    (faceSignedArealAverage_smooth E.open_s E.convex_s hS₀ (by
      exact (E.fields.smooth.1.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun _ hr => ⟨E.zero_u,hr⟩))).continuousOn
  have hv₀ : v (0,0) = 1 := by
    have hNear : (fun r : ℝ => v (0,r)) =ᶠ[𝓝[>] (0 : ℝ)]
        faceSignedArealAverage (fun s => D.k (0,s)) := by
      filter_upwards [Ioo_mem_nhdsGT E.rim_pos] with r hr
      exact hLine r ⟨hr.1,hr.2.le⟩
    have hC : ContinuousAt (fun r : ℝ => v (0,r)) 0 :=
      (hv.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hr => ⟨E.zero_u,hr⟩)).continuousAt (E.open_s.mem_nhds hS₀)
    have h := tendsto_nhds_unique_of_eventuallyEq
      (hC.tendsto.mono_left nhdsWithin_le_nhds)
      ((hMean.continuousAt (E.open_s.mem_nhds hS₀)).tendsto.mono_left nhdsWithin_le_nhds) hNear
    rw [h]
    simp [faceSignedArealAverage, show D.k (0,0) = 1 from (E.fields.vertex 0 E.zero_u).2.2.2.1]
  refine ⟨v,hv,hFactor,hv₀,?_⟩
  intro r hr
  have hr' : r ∈ Icc 0 E.rim := hr
  have hLapse : |v (0,r) - 1| ≤ 1/8 := by
    rcases hr.1.eq_or_lt with h | h
    · subst r
      norm_num [hv₀]
    rw [hLine r ⟨h,hr.2⟩]
    have hTr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t*r ∈ Icc 0 E.rim :=
      ⟨mul_nonneg ht.1 h.le,(mul_le_of_le_one_left h.le ht.2).trans hr.2⟩
    have hInt : IntervalIntegrable (fun t : ℝ => D.k (0,t*r)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      exact hKC.comp (continuous_id.mul continuous_const).continuousOn (fun t ht => E.arc (hTr t ht))
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => D.k (0,t*r) - 1) (a := 0) (b := 1) (C := 1/8) (by
        rw [uIoc_of_le zero_le_one]
        intro t ht
        rw [Real.norm_eq_abs]
        exact hK (t*r) (hTr t (Ioc_subset_Icc_self ht)))
    simpa [faceSignedArealAverage, intervalIntegral.integral_sub hInt intervalIntegrable_const,
      Real.norm_eq_abs] using hh
  obtain ⟨hRad,hCross,hU⟩ := hScalar r hr'
  refine ⟨hK r hr',hLapse,?_,hU⟩
  let x := r * φr D r
  let y := r * φu D r
  have hvB : |v (0,r)| ≤ 9/8 := by
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hLapse
    constructor <;> linarith
  have hγ := QG.Geometry.gamma_pos c
  have hR : |v (0,r) * (c.gamma * x^2 / 4)| ≤ 9/8 * (1/4) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ c.gamma * x^2 / 4)]
    exact mul_le_mul hvB (by linarith only [hRad]) (by positivity) (by norm_num)
  rw [show c.gamma / 4 * v (0,r) * r^2 * (φr D r)^2 -
      c.gamma / 2 * r^2 * φr D r * φu D r =
      v (0,r) * (c.gamma * x^2 / 4) - c.gamma / 2 * x * y by dsimp [x,y]; ring]
  have hSum := abs_sub_le (v (0,r) * (c.gamma * x^2 / 4)) 0 (c.gamma / 2 * x * y)
  simp only [sub_zero,zero_sub,abs_neg] at hSum
  linarith only [hSum,hR, (show |c.gamma / 2 * x * y| ≤ 1/8 from hCross)]

end QG.Scalar.Laboratory
