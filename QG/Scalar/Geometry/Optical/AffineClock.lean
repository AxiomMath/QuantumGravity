import QG.Scalar.Measurements.Stations.Optics.StationOpticalArc
import QG.Scalar.Measurements.Stations.Optics.StationOpticalCoordinate
import QG.Scalar.Measurements.Stations.Optics.StationOpticalLaw
import QG.Scalar.Measurements.Stations.Optics.StationOpticalPullback
import QG.Scalar.Measurements.Stations.Optics.StationOpticalTerms
import QG.Scalar.Measurements.Stations.Optics.StationOpticalTranslate

/-! The equatorial affine primitive and the conformal factor on the same marked incoming ray. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Stations
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Optical

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedDiamond_integralClock from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondAssembly

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

private theorem affineClock_axis {τ ε b : ℝ} {ψ α v : QuotientPoint → ℝ}
    {F : QuotientPoint → QuotientPoint} (S : StationOpticalSlice τ ε ψ α v F)
    (hb : b ∈ stationOpticalInterval ε) :
    Real.sqrt (α (F (b,0))^2 * (fderiv ℝ F (b,0) (1,1)).1 *
      (fderiv ℝ F (b,0) (1,-1)).1) = -deriv S.K b := by
  let O := stationOpticalSquare ε
  let p : QuotientPoint := (b,0)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hp : p ∈ O := ⟨hb,neg_lt_zero.mpr S.width,S.width⟩
  have hOnAxis (s : ℝ) (hs : s ∈ stationOpticalInterval ε) :
      F (s,0) = ((F (s,0)).1,0) := by
    have h := congrArg Prod.snd (S.reflect (s,0) ⟨hs,neg_lt_zero.mpr S.width,S.width⟩)
    simp only [neg_zero] at h
    exact Prod.ext rfl (by linarith)
  have hD := (S.smooth.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  let J : QuotientPoint →L[ℝ] QuotientPoint :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hJ (q : QuotientPoint) : J q = (q.1,-q.2) := rfl
  have hJp : J p = p := by simp [hJ,p]
  have hMirror : F ∘ J =ᶠ[𝓝 p] J ∘ F := by
    filter_upwards [hO.mem_nhds hp] with q hq
    simpa only [Function.comp_apply,hJ] using S.reflect q hq
  have hDerivJ : fderiv ℝ F p ∘L J = J ∘L fderiv ℝ F p := by
    have hLeft := (show DifferentiableAt ℝ F (J p) by rw [hJp]; exact hD).hasFDerivAt.comp
      p J.hasFDerivAt
    have hRight := J.hasFDerivAt.comp p hD.hasFDerivAt
    have hEq := hLeft.unique (hRight.congr_of_eventuallyEq hMirror)
    simpa only [hJp] using hEq
  have hSame : (fderiv ℝ F p (1,1)).1 = (fderiv ℝ F p (1,-1)).1 := by
    have h := congrArg (fun L : QuotientPoint →L[ℝ] QuotientPoint => (L (1,-1)).1) hDerivJ
    simpa only [ContinuousLinearMap.comp_apply,hJ,neg_neg] using h
  have hTimeSlope : (fderiv ℝ F p (1,0)).1 = (fderiv ℝ F p (1,1)).1 := by
    have hVec : ((1,1) : QuotientPoint) + (1,-1) = (2 : ℝ) • ((1,0) : QuotientPoint) := by
      apply Prod.ext <;> norm_num [Prod.smul_mk]
    have h := congrArg (fun q => (fderiv ℝ F p q).1) hVec
    rw [map_add,map_smul] at h
    change (fderiv ℝ F p (1,1)).1 + (fderiv ℝ F p (1,-1)).1 =
      2 * (fderiv ℝ F p (1,0)).1 at h
    linarith only [h,hSame]
  let T (s : ℝ) := (F (s,0)).1
  have hT : HasDerivAt T (fderiv ℝ F p (1,0)).1 b := by
    have hLine : HasDerivAt (fun s : ℝ => (s,(0:ℝ))) (1,0) b :=
      (hasDerivAt_id' b).prodMk (hasDerivAt_const b 0)
    exact hD.hasFDerivAt.fst.comp_hasDerivAt_of_eq b hLine rfl
  have hSource : (S.y,T b,0) ∈ S.H.source := by
    have h := S.image p hp
    rw [show F p = (T b,0) from hOnAxis b hb] at h
    exact h
  have hC : HasDerivAt (fun s => S.C (s,0)) (-α (F p)) (T b) := by
    simpa only [← show F p = (T b,0) from hOnAxis b hb] using S.axis (T b) hSource
  have hClock : (fun s => S.C (T s,0)) =ᶠ[𝓝 b] S.K := by
    filter_upwards [isOpen_Ioo.mem_nhds hb] with s hs
    rw [← show F (s,0) = (T s,0) from hOnAxis s hs,
      S.clock (s,0) ⟨hs,neg_lt_zero.mpr S.width,S.width⟩,add_zero]
  have hK := ((hC.comp b hT).congr_of_eventuallyEq hClock.symm).deriv
  rw [hTimeSlope] at hK
  have hPos : 0 ≤ α (F p) * (fderiv ℝ F p (1,1)).1 :=
    mul_nonneg (S.pos _ (S.image p hp)).2.1.le (S.jets p hp).1.le
  change Real.sqrt (α (F p)^2 * (fderiv ℝ F p (1,1)).1 *
    (fderiv ℝ F p (1,-1)).1) = _
  rw [← hSame, show α (F p)^2 * (fderiv ℝ F p (1,1)).1 *
    (fderiv ℝ F p (1,1)).1 = (α (F p) * (fderiv ℝ F p (1,1)).1)^2 by ring,
    Real.sqrt_sq hPos,hK]
  ring

/-- The registered affine primitive on the incoming ray is the integrated optical factor,
normalized by its positive square root at the axis. -/
theorem affine_clock {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {u θ : Param} {τ ε b : ℝ}
    {F : QuotientPoint → QuotientPoint} (B : SeedBox e hχ b τ u) (hθ : θ ∈ B.V)
    (S : StationOpticalSlice τ ε (singletonPsi e (B.z θ)) (singletonLapse e (B.z θ))
      (seedUpper_speed (singletonPsi e (B.z θ)) (singletonLapse e (B.z θ))
        (singletonShift e (B.z θ))) F) (hb : 2*b < ε) {r : ℝ} (hr : r ∈ Icc 0 b) :
    (B.D θ).affine (stationOpticalRadius e (B.z θ) F (b-r,r)) *
      Real.sqrt (stationOpticalFactor e (B.z θ) F (b,0)) =
      ∫ y in (0:ℝ)..r, stationOpticalFactor e (B.z θ) F (b-y,y) := by
  obtain ⟨P,hz,hRealize,_⟩ := (B.tracks θ hθ).chart
  obtain ⟨Sphere,_⟩ := B.spherical θ
  let D := P.realize hχ hz
  let z := B.z θ
  let O := stationOpticalSquare ε
  let area := stationOpticalRadius e z F
  let E := stationOpticalFactor e z F
  let ray (s : ℝ) : QuotientPoint := (b-s,s)
  let R (s : ℝ) := area (ray s)
  let ρ := -deriv S.K b
  let Q (p : QuotientPoint) : QuotientPoint := (S.K (p.1+p.2)-S.K b,area p)
  have hbε : b < ε := by linarith [P.radius_pos]
  have hbI : b ∈ stationOpticalInterval ε :=
    ⟨(neg_lt_zero.mpr S.width).trans P.radius_pos,hbε⟩
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hRay (s : ℝ) (hs : s ∈ Icc 0 b) : ray s ∈ O := by
    exact ⟨⟨by linarith [hs.2,S.width],by linarith [hs.1]⟩,
      ⟨(neg_lt_zero.mpr S.width).trans_le hs.1,hs.2.trans_lt hbε⟩⟩
  obtain ⟨I,hI,hConvex,hSub,hR,hRD,hR₀,hRb⟩ := S.incomingRadius hχ hz P hbε
  change ContDiffOn ℝ ∞ R I at hR
  change ∀ s ∈ I, 0 < deriv R s at hRD
  change R 0 = 0 at hR₀
  change R b = P.rim at hRb
  have hMono : StrictMonoOn R I := strictMonoOn_of_deriv_pos hConvex hR.continuousOn
    (fun t ht => hRD t (interior_subset ht))
  have hMap (s : ℝ) (hs : s ∈ Icc 0 b) : R s ∈ Icc 0 P.rim := by
    have hLow := hMono.monotoneOn (hSub ⟨le_rfl,P.radius_pos.le⟩) (hSub hs) hs.1
    have hHigh := hMono.monotoneOn (hSub hs) (hSub ⟨P.radius_pos.le,le_rfl⟩) hs.2
    exact ⟨hR₀ ▸ hLow,hRb ▸ hHigh⟩
  have hArc : ∀ s ∈ Icc 0 P.rim, P.q (0,s) ∈ Icc 0 (2*b) ×ˢ Icc 0 b := by
    have h := B.stationOpticalArc hθ
    rw [← hRealize] at h
    exact h
  have hTranslate := S.translate hχ hz P hb hArc b
  have hDate (p : QuotientPoint) (hp : p ∈ O) : (F p).1 ∈ Ioo (-τ) τ :=
    S.date _ (S.image p hp)
  obtain ⟨hPsi,hLapse,_⟩ := seedRaw_regularFields hχ hz P.regular
  have hSite : MapsTo F O (Ioo (-τ) τ ×ˢ (univ : Set ℝ)) :=
    fun p hp => ⟨hDate p hp,mem_univ _⟩
  have hArea : ContDiffOn ℝ ∞ area O := ((hPsi.comp S.smooth hSite).pow 2).mul S.smooth.snd
  have hFDeriv := S.smooth.continuousOn_fderiv_of_isOpen hO (by simp)
  have hE : ContinuousOn E O :=
    ((((hLapse.comp S.smooth hSite).continuousOn.pow 2).mul
      (hFDeriv.clm_apply continuousOn_const).fst).mul (hFDeriv.clm_apply continuousOn_const).fst :
      ContinuousOn E O)
  have hρ : 0 < ρ := by
    have h := (S.speed (b,0) (by simpa only [ray,sub_zero] using hRay 0 ⟨le_rfl,P.radius_pos.le⟩)).2
    simpa only [add_zero,ρ,neg_pos] using h
  have hFactor₀ : Real.sqrt (E (b,0)) = ρ := affineClock_axis S hbI
  have hOnRay (s : ℝ) : Q (ray s) = (0,R s) := by
    simp only [Q,ray,R,sub_add_cancel,sub_self]
  have hPull (s : ℝ) (hs : s ∈ Ioc 0 b) : E (ray s) = ρ * deriv R s * P.fields.k (0,R s) := by
    let p := ray s
    have hs' : s ∈ Icc 0 b := ⟨hs.1.le,hs.2⟩
    have hp : p ∈ O := hRay s hs'
    have hRpos : 0 < R s := by
      have h := hMono (hSub ⟨le_rfl,P.radius_pos.le⟩) (hSub hs') hs.1
      rwa [hR₀] at h
    have hQMem : Q p ∈ P.U ×ˢ P.S := by
      rw [show Q p = (0,R s) from hOnRay s]
      exact ⟨P.zero_u,P.arc (hMap s hs')⟩
    have hK := (S.speed p hp).1.differentiableAt (by simp)
    let σ : QuotientPoint →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    have hSum : HasFDerivAt (fun q : QuotientPoint => q.1+q.2) σ p :=
      (hasFDerivAt_fst (p := p)).add (hasFDerivAt_snd (p := p))
    have hAD := (hArea.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    have hQD := ((hK.hasDerivAt.comp_hasFDerivAt p hSum).sub_const (S.K b)).prodMk hAD.hasFDerivAt
    change HasFDerivAt Q _ p at hQD
    have hRayD : HasDerivAt ray (-1,1) s := by
      simpa only [ray,Pi.sub_apply,zero_sub] using
        ((hasDerivAt_const s b).sub (hasDerivAt_id' s)).prodMk (hasDerivAt_id' s)
    have hIncoming : deriv R s = -fderiv ℝ area p (1,-1) := by
      have h := (hAD.hasFDerivAt.comp_hasDerivAt (f := ray) s hRayD).deriv
      change deriv R s = fderiv ℝ area p (-1,1) at h
      rw [h,show ((-1,1) : QuotientPoint) = -((1,-1) : QuotientPoint) by simp [Prod.neg_mk],map_neg]
    have hpSum : p.1+p.2 = b := sub_add_cancel b s
    have hPlus : fderiv ℝ Q p (1,1) = (-2*ρ,fderiv ℝ area p (1,1)) := by
      rw [hQD.fderiv,ContinuousLinearMap.prod_apply]
      refine Prod.ext ?_ rfl
      change (deriv S.K (p.1+p.2) * (1+1)) = -2*ρ
      rw [hpSum]
      simp only [ρ]
      ring
    have hMinus : fderiv ℝ Q p (1,-1) = (0,-deriv R s) := by
      rw [hQD.fderiv]
      apply Prod.ext _ _
      · change deriv S.K (p.1+p.2) * (1+ -1) = 0
        ring
      · change fderiv ℝ area p (1,-1) = -deriv R s
        rw [hIncoming,neg_neg]
    -- The charts agree locally in both variables, so their full derivatives agree on the ray.
    have hRaw : P.q =ᶠ[𝓝 (Q p)] S.raw b := by
      rw [show Q p = (0,R s) from hOnRay s]
      simpa only [sub_self,add_zero,Prod.eta] using hTranslate (R s) ⟨hRpos,(hMap s hs').2⟩
    have hEq : P.q ∘ Q =ᶠ[𝓝 p] F := by
      filter_upwards [hQD.continuousAt.tendsto.eventually hRaw,hO.mem_nhds hp] with w hw hWO
      have hRec := S.recover (S.image w hWO) b
      rw [S.clock w hWO] at hRec
      exact hw.trans hRec
    have hFDiff := (S.smooth.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    have hJet := (hFDiff.hasFDerivAt.congr_of_eventuallyEq hEq).fderiv
    have hPair := P.stationOpticalPullback (E := E p) hQMem
      (show 0 < (Q p).2 by rw [show Q p = (0,R s) from hOnRay s]; exact hRpos)
      hQD.differentiableAt hρ hPlus hMinus ?_
    · simpa only [hOnRay s,p] using hPair.2
    · dsimp only
      intro n hn
      rw [hJet,hEq.eq_of_nhds]
      have hDateD : (F p).1 ∈ (B.D θ).slab := (B.slab θ).symm ▸ hDate p hp
      obtain ⟨_,_,hOut,hInc⟩ := S.jets p hp
      let W := fderiv ℝ F p (1,1)
      let V := fderiv ℝ F p (1,-1)
      change metricPair (Canonical.waitMetric e [(z,0)] 0 ((F p).1,(F p).2 • n))
        (W.1,W.2 • n) (W.1,W.2 • n) = 0 ∧
        metricPair (Canonical.waitMetric e [(z,0)] 0 ((F p).1,(F p).2 • n))
          (W.1,W.2 • n) (V.1,V.2 • n) = -2*E p
      have hW : (W.1,W.2 • n) =
          (W.1,(seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
            ((F p).1,-(F p).2) * W.1) • n) :=
        Prod.ext rfl (congrArg (fun t : ℝ => t • n) hOut)
      have hV : (V.1,V.2 • n) =
          (V.1,(-seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
            (F p) * V.1) • n) := Prod.ext rfl (congrArg (fun t : ℝ => t • n) hInc)
      rw [hW,hV]
      exact Sphere.stationOpticalLaw hDateD (S.radius p hp hs.1) n hn
  have hAffD (s : ℝ) (hs : s ∈ Icc 0 b) :
      HasDerivAt (fun t => D.affine (R t) * ρ)
        (P.fields.k (0,R s) * deriv R s * ρ) s := by
    have hAff := (seedDiamond_integralClock P.open_s P.convex_s P.zero_u P.rim_pos P.arc
      P.fields.smooth.1 P.fields.k_pos).2.2.2 _ (P.arc (hMap s hs))
    exact (hAff.comp s ((hR.contDiffAt (hI.mem_nhds (hSub hs))).differentiableAt (by simp)).hasDerivAt).mul_const ρ
  have hSub' : Icc 0 r ⊆ Icc 0 b := fun _ hs => ⟨hs.1,hs.2.trans hr.2⟩
  have hInt : IntervalIntegrable (fun y => E (ray y)) volume 0 r :=
    ((hE.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
      (fun _ hs => hRay _ (hSub' hs))).mono (uIcc_of_le hr.1).subset).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (fun y hy => (hAffD y (hSub' hy)).continuousAt.continuousWithinAt)
    (fun y hy => by
      have hy' : y ∈ Ioc 0 b := ⟨hy.1,hy.2.le.trans hr.2⟩
      have h := hAffD y ⟨hy'.1.le,hy'.2⟩
      convert h using 1
      rw [hPull y hy']
      ring) hInt
  rw [hR₀,D.ends.1,zero_mul,sub_zero] at hFTC
  rw [← hRealize]
  change D.affine (R r) * Real.sqrt (E (b,0)) = _
  rw [hFactor₀]
  exact hFTC.symm

end QG.Scalar.Geometry.Optical
