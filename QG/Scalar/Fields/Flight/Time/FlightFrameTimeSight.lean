import QG.Scalar.Measurements.Stations.Optics.StationOpticalData

/-! The time derivative and smoothness of the station optical chart. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations Set Metric

set_option autoImplicit false

open scoped ContDiff InnerProductSpace
variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {center : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center}

theorem flight_frame_time_sight (A : StationOpticalPair B (2*b) ε cap O Q)
    {θ : Param} (hθ : θ ∈ closedBall center B.r)
    {s r : ℝ} (hs : s ∈ Icc 0 b) (hr : r ∈ Icc 0 (2*b)) (a : Space3) :
    let v := fun t : Param × QuotientPoint =>
      fderiv ℝ (fun z => Q (t.1,z)) t.2 (1,0)
    let u := (θ,s,r)
    ContDiffAt ℝ ∞ Q u ∧ ContDiffAt ℝ ∞ v u ∧
      HasDerivAt (fun t => (Q (θ,t,r)).1) (v u).1 s ∧
      HasDerivAt (fun t => (Q (θ,t,r)).2 • a) ((v u).2 • a) s := by
  intro v u
  let U : Set (Param × QuotientPoint) := O ×ˢ stationOpticalSquare ε
  have hOpen : IsOpen U := A.patch.opened.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hb : 0 < b := B.spans.1
  have hε : 2*b < ε := by linarith only [hb, A.lengths.2]
  have hInterval (t : ℝ) (ht : t ∈ Icc 0 (2*b)) : t ∈ Ioo (-ε) ε :=
    ⟨by linarith only [ht.1, hε, hb], ht.2.trans_lt hε⟩
  have hu : u ∈ U :=
    ⟨A.covers hθ, hInterval s ⟨hs.1, hs.2.trans (by linarith only [hb])⟩, hInterval r hr⟩
  have hQ : ContDiffAt ℝ ∞ Q u := A.patch.smooth.contDiffAt (hOpen.mem_nhds hu)
  have hSlice (q : Param × QuotientPoint) (hq : q ∈ U) :
      v q = fderiv ℝ Q q (0,1,0) := by
    let E : QuotientPoint →L[ℝ] Param × QuotientPoint :=
      (0 : QuotientPoint →L[ℝ] Param).prod (ContinuousLinearMap.id ℝ QuotientPoint)
    have hE : HasFDerivAt (fun z : QuotientPoint => (q.1,z)) E q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hQq := ((A.patch.smooth.contDiffAt (hOpen.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (hQq.comp q.2 hE).fderiv (1,0)
  have hJoint : ContDiffOn ℝ ∞ (fun q => fderiv ℝ Q q (0,1,0)) U :=
    (A.patch.smooth.fderiv_of_isOpen hOpen (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hV : ContDiffAt ℝ ∞ v u :=
    (hJoint.congr hSlice).contDiffAt (hOpen.mem_nhds hu)
  have hTime : HasDerivAt (fun t : ℝ => (θ,t,r)) (0,1,0) s :=
    (hasDerivAt_const s θ).prodMk ((hasDerivAt_id' s).prodMk (hasDerivAt_const s r))
  have hAlong : HasDerivAt (fun t => Q (θ,t,r)) (v u) s := by
    rw [hSlice u hu]
    exact (hQ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hTime
  have hRadius : HasDerivAt (fun t => (Q (θ,t,r)).2) (v u).2 s := hAlong.snd
  exact ⟨hQ, hV, hAlong.fst, hRadius.smul_const a⟩

end QG.Scalar.Fields
