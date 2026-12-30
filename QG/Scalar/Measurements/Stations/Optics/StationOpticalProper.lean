import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointTaylor
import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal
import QG.ScalarModel.NullFace

/-! A jointly smooth proper clock on the optical axis. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.Scalar.Laboratory
open QG.ScalarModel.Null (Param)
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open private incoming_fibre_chart from QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal

set_option autoImplicit false

theorem stationOpticalProper {θ : Param} {T A B : Param × ℝ → ℝ}
    (hp : 0 < A (θ,0))
    (ht : 0 < deriv (fun s => T (θ,s)) 0)
    (hZ : ∀ᶠ y in 𝓝 θ, T (y,0) = 0)
    (hB : ∀ᶠ p : Param × ℝ in 𝓝 (θ,0), B (p.1,T p) = p.2)
    (hTs : ∀ᶠ p : Param × ℝ in 𝓝 (θ,0), ContDiffAt ℝ ∞ T p)
    (hAs : ∀ᶠ p : Param × ℝ in 𝓝 (θ,0), ContDiffAt ℝ ∞ A p) :
    ∃ K : Param × ℝ → ℝ,
      (∀ᶠ y in 𝓝 θ, K (y,0) = 0) ∧
      ∀ᶠ p : Param × ℝ in 𝓝 (θ,0), ContDiffAt ℝ ∞ K p ∧
        deriv (fun s => K (p.1,s)) p.2 < 0 ∧
        HasDerivAt (fun t => K (p.1,B (p.1,t))) (-A p) p.2 := by
  have hApos : ∀ᶠ p : Param × ℝ in 𝓝 (θ,0), 0 < A p :=
    hAs.self_of_nhds.continuousAt.tendsto (isOpen_Ioi.mem_nhds hp)
  have hBoth : ∀ᶠ p : Param × ℝ in 𝓝 (θ,0),
      B (p.1,T p) = p.2 ∧ ContDiffAt ℝ ∞ T p ∧ ContDiffAt ℝ ∞ A p ∧ 0 < A p :=
    hB.and (hTs.and (hAs.and hApos))
  obtain ⟨ε,hε,hSmall⟩ := Metric.mem_nhds_iff.mp hBoth
  let O := ball θ ε
  let I := ball (0 : ℝ) ε
  let W := O ×ˢ I
  have ho : IsOpen O := isOpen_ball
  have hi : IsOpen I := isOpen_ball
  have hc : Convex ℝ I := convex_ball _ _
  have hW : IsOpen W := ho.prod hi
  have hI₀ : (0 : ℝ) ∈ I := mem_ball_self hε
  have hW₀ : (θ,0) ∈ W := ⟨mem_ball_self hε,hI₀⟩
  have hLocal (p : Param × ℝ) (hp : p ∈ W) :
      B (p.1,T p) = p.2 ∧ ContDiffAt ℝ ∞ T p ∧ ContDiffAt ℝ ∞ A p ∧ 0 < A p :=
    hSmall (by rw [← ball_prod_same]; exact hp)
  have hT : ContDiffOn ℝ ∞ T W := fun p hp => (hLocal p hp).2.1.contDiffWithinAt
  have hA : ContDiffOn ℝ ∞ A W := fun p hp => (hLocal p hp).2.2.1.contDiffWithinAt
  let J (p : Param × ℝ) := -(p.2 * seedFibreMean A p)
  have hJ : ContDiffOn ℝ ∞ J W :=
    (contDiffOn_snd.mul (seedFibreMean_smooth ho hi hc hI₀ hA)).neg
  have hJIntegral (y : Param) (t : ℝ) : J (y,t) = -(∫ s in (0 : ℝ)..t, A (y,s)) := by
    change -(t * seedFibreMean A (y,t)) = _
    rw [seedFibreMean_mul_eq_integral]
  have hJDeriv (y : Param) (hy : y ∈ O) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s => J (y,s)) (-A (y,t)) t := by
    have hRead : ContinuousOn (fun s => A (y,s)) I := hA.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hy,hs⟩)
    have hSeg : uIcc 0 t ⊆ I := hc.ordConnected.uIcc_subset hI₀ ht
    have h := intervalIntegral.integral_hasDerivAt_right ((hRead.mono hSeg).intervalIntegrable)
      (hRead.stronglyMeasurableAtFilter hi t ht) (hRead.continuousAt (hi.mem_nhds ht))
    exact h.neg.congr_of_eventuallyEq (Eventually.of_forall (hJIntegral y))
  have hTSlice (p : Param × ℝ) (hp : p ∈ W) :
      HasDerivAt (fun s => T (p.1,s)) (seedFibreDerivative T p) p.2 :=
    ((hLocal p hp).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have ht₀ : 0 < seedFibreDerivative T (θ,0) := (hTSlice (θ,0) hW₀).deriv ▸ ht
  have hTD := seedFibreDerivative_smooth ho hi hT
  have hTPos : ∀ᶠ p : Param × ℝ in 𝓝 (θ,0), 0 < seedFibreDerivative T p :=
    (hTD.contDiffAt (hW.mem_nhds hW₀)).continuousAt.tendsto (isOpen_Ioi.mem_nhds ht₀)
  obtain ⟨H,hSrc₀,hSub,hH,_⟩ := incoming_fibre_chart hW hT hW₀ ht.ne'
  have hT₀ : T (θ,0) = 0 := hZ.self_of_nhds
  have hH₀ : H (θ,0) = (θ,0) := by rw [hH,hT₀]
  have hTarget₀ : (θ,0) ∈ H.target := hH₀ ▸ H.map_source hSrc₀
  have hRight (q : Param × ℝ) (hq : q ∈ H.target) : T (q.1,B (q.1,q.2)) = q.2 := by
    let p := H.symm q
    have hp : p ∈ W := hSub (H.map_target hq)
    have hImage : (p.1,T p) = q := (hH p).symm.trans (H.right_inv hq)
    obtain ⟨hFirst,hDate⟩ := Prod.mk.inj hImage
    have hFoot : B (q.1,q.2) = p.2 := by
      rw [← hFirst, ← hDate]
      exact (hLocal p hp).1
    have hPoint : (q.1,B (q.1,q.2)) = p := Prod.ext hFirst.symm hFoot
    exact (congrArg T hPoint).trans hDate
  let F (p : Param × ℝ) := (p.1,T p)
  let K (p : Param × ℝ) := J (F p)
  have hFAt (p : Param × ℝ) (hp : p ∈ W) : ContDiffAt ℝ ∞ F p :=
    contDiffAt_fst.prodMk (hLocal p hp).2.1
  have hF₀ : F (θ,0) = (θ,0) := by simp [F,hT₀]
  have hFW : ∀ᶠ p in 𝓝 (θ,0), F p ∈ W :=
    (hFAt _ hW₀).continuousAt.tendsto (hW.mem_nhds (hF₀.symm ▸ hW₀))
  refine ⟨K, hZ.mono (fun y hy => by simp [K,F,J,hy]), ?_⟩
  filter_upwards [hW.mem_nhds hW₀,hFW,hTPos,H.open_target.mem_nhds hTarget₀] with p hp hFp hTp hTarget
  refine ⟨(hJ.contDiffAt (hW.mem_nhds hFp)).comp p (hFAt p hp), ?_, ?_⟩
  · have hDeriv := (hJDeriv p.1 hFp.1 (T p) hFp.2).comp p.2 (hTSlice p hp)
    have hSlope := hDeriv.deriv
    change deriv (fun s => K (p.1,s)) p.2 = _ at hSlope
    rw [hSlope]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hLocal (F p) hFp).2.2.2) hTp
  · have hLine : Continuous (fun s : ℝ => (p.1,s)) := continuous_const.prodMk continuous_id
    have hSlice : ∀ᶠ t in 𝓝 p.2, (p.1,t) ∈ H.target :=
      hLine.continuousAt.tendsto (H.open_target.mem_nhds hTarget)
    have hNear : (fun t => K (p.1,B (p.1,t))) =ᶠ[𝓝 p.2] fun t => J (p.1,t) :=
      hSlice.mono fun t ht => by
        change J (p.1,T (p.1,B (p.1,t))) = J (p.1,t)
        rw [hRight (p.1,t) ht]
    exact (hJDeriv p.1 hp.1 p.2 hp.2).congr_of_eventuallyEq hNear

end QG.Scalar.Measurements.Stations
