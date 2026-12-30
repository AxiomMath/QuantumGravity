import QG.Scalar.Measurements.Stations.Rays.StationPolarBounds

/-! A uniform rate bound for the joint family of signed charts. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- One neighborhood controls both rates for every mark and cut in the family. -/
theorem stationJointRates {a : ℝ}
    {K : Param × ℝ → ℝ} {R : Param × QuotientPoint → ℝ}
    (hK : ContDiffAt ℝ ∞ K ((0,a),0)) (hR : ContDiffAt ℝ ∞ R ((0,a),0,0)) :
    ∃ δ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ y ∈ ball ((0,a) : Param) δ,
      ∀ b ∈ Ioo 0 δ, ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 →
        let Q := fun q : QuotientPoint => (K (y,q.1+q.2)-K (y,b), R (y,q))
        ‖stationPolarRho Q p‖ ≤ C ∧ ‖-(stationPolarRho Q p * stationPolarKappa Q p)‖ ≤ C := by
  let o : (Param × ℝ) × QuotientPoint := (((0,a),0),0,0)
  let chart (x : (Param × ℝ) × QuotientPoint) :=
    (K (x.1.1,x.2.1+x.2.2) - K x.1,R (x.1.1,x.2))
  have hChart : ContDiffAt ℝ ∞ chart o := by
    have hTime : ContDiff ℝ ∞
        (fun x : (Param × ℝ) × QuotientPoint => (x.1.1,x.2.1+x.2.2)) :=
      contDiff_fst.fst.prodMk (contDiff_snd.fst.add contDiff_snd.snd)
    have hRad : ContDiff ℝ ∞ (fun x : (Param × ℝ) × QuotientPoint => (x.1.1,x.2)) :=
      contDiff_fst.fst.prodMk contDiff_snd
    have hK' : ContDiffAt ℝ ∞ K (o.1.1,o.2.1+o.2.2) := by
      simpa only [o,zero_add] using hK
    exact ((hK'.comp o hTime.contDiffAt).sub (hK.comp o contDiffAt_fst)).prodMk
      (hR.comp o hRad.contDiffAt)
  let ρ (x : (Param × ℝ) × QuotientPoint) := -(fderiv ℝ chart x (0,(1,1))).1 / 2
  let κ (x : (Param × ℝ) × QuotientPoint) := -(fderiv ℝ chart x (0,(1,-1))).2
  let rates (x : (Param × ℝ) × QuotientPoint) := (ρ x,-(ρ x * κ x))
  have hChart₁ : ContDiffAt ℝ 1 chart o := hChart.of_le (by simp)
  have hF := hChart₁.continuousAt_fderiv one_ne_zero
  have hρ : ContinuousAt ρ o :=
    ((hF.clm_apply continuousAt_const).fst.neg).div_const 2
  have hκ : ContinuousAt κ o := (hF.clm_apply continuousAt_const).snd.neg
  have hRates : ContinuousAt rates o := hρ.prodMk (hρ.mul hκ).neg
  let C := ‖rates o‖ + 1
  have hBound : ∀ᶠ x in 𝓝 o, ‖rates x‖ < C :=
    hRates.norm.eventually_lt_const (lt_add_one _)
  have hDiff : ∀ᶠ x in 𝓝 o, DifferentiableAt ℝ chart x :=
    (hChart₁.eventually (by simp)).mono fun _ hx => hx.differentiableAt_one
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hDiff.and hBound)
  refine ⟨δ,hδ,C,le_add_of_nonneg_left (norm_nonneg _),?_⟩
  intro y hy b hb p hp₁ hpb hp₂ Q
  have hRealBall {t : ℝ} (ht : 0 ≤ t) (ht' : t < δ) : t ∈ ball (0:ℝ) δ := by
    rw [Real.ball_eq_Ioo,zero_sub,zero_add]
    exact ⟨(neg_lt_zero.mpr hδ).trans_le ht,ht'⟩
  have hSum := hpb.trans_lt hb.2
  have hPoint : ((y,b),p) ∈ ball o δ := by
    unfold o
    rw [← ball_prod_same (((0,a),0) : Param × ℝ) ((0,0) : QuotientPoint) δ,
      ← ball_prod_same ((0,a) : Param) (0:ℝ) δ,← ball_prod_same (0:ℝ) (0:ℝ) δ]
    exact ⟨⟨hy,hRealBall hb.1.le hb.2⟩,
      hRealBall hp₁ ((le_add_of_nonneg_right hp₂).trans_lt hSum),
      hRealBall hp₂ ((le_add_of_nonneg_left hp₁).trans_lt hSum)⟩
  obtain ⟨hd,hRatesBound⟩ := hBall hPoint
  have hSlice (v : QuotientPoint) :
      fderiv ℝ Q p v = fderiv ℝ chart ((y,b),p) (0,v) := by
    have hPair := (hasFDerivAt_const (𝕜 := ℝ) (y,b) p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p)
    have hComp := (hd.hasFDerivAt.comp p hPair).fderiv
    exact congrArg (fun L : QuotientPoint →L[ℝ] QuotientPoint => L v) hComp
  have hρEq : stationPolarRho Q p = ρ ((y,b),p) := by
    unfold stationPolarRho ρ
    rw [hSlice]
  have hκEq : stationPolarKappa Q p = κ ((y,b),p) := by
    unfold stationPolarKappa κ
    rw [hSlice]
  rw [hρEq,hκEq]
  exact ⟨(norm_fst_le (rates ((y,b),p))).trans hRatesBound.le,
    (norm_snd_le (rates ((y,b),p))).trans hRatesBound.le⟩

end QG.Scalar.Measurements.Stations
