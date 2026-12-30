import QG.Scalar.Measurements.Stations.IncomingFit
import QG.Scalar.Measurements.Stations.Optics.SeedPrior
import QG.Canonical.StationPlacement

/-! Uniform ADM date and affine secants on the original seed family. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Canonical.Stations Canonical.StationPlacement
open Geometry.Dirichlet (StationaryEnergy)
open private prior_positive_strength from QG.Scalar.Measurements.Stations.SeedInteriorFits
open private affine_hasDerivAt from QG.Scalar.Measurements.Stations.MarkedRadius

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C : ℝ} {center θ : Param} {H : Harmonics}

/-- Every positive areal point at or below the top of the common
affine band hits on the original incoming graph between b/12 and 2b. -/
theorem SeedBox.hit_date_bounds (B : SeedBox e hχ b τ center) (hθ : θ ∈ B.V)
    {r : ℝ} (hr : r ∈ Ioc 0 (B.D θ).rim) (hBand : (B.D θ).affine r ≤ 7*b/8) :
    date (B.D θ) r ∈ Ioo (b/12) (2*b) := by
  obtain ⟨hb,hWide,m,hm,hSpans⟩ := B.spans
  have hTube := B.tracks θ hθ
  obtain ⟨E,hs,hE,hGraph⟩ := hTube.chart
  have hRadius : r ≤ (B.D θ).affine r := by
    rw [← hE] at hr ⊢
    exact (radial_clock_lower E hχ hs _ (Ioc_subset_Icc_self hr)).2
  let s := fun t => B.tube.σ ((θ,b),t)
  have hSigned : Icc (b/12) (2*b) ⊆ Ioo (-B.tube.ε) B.tube.ε := by
    intro t ht
    exact ⟨by linarith [ht.1],ht.2.trans_lt hWide⟩
  have hCont : ContinuousOn s (Icc (b/12) (2*b)) := by
    intro t ht
    exact ((hTube.continuous _ (hSigned ht)).comp (f := fun u => ((θ,b),u))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hBetween : r ∈ Ioo (s (2*b)) (s (b/12)) :=
    ⟨(hSpans θ hθ).1.trans ((neg_lt_zero.mpr hm).trans hr.1),
      (hRadius.trans hBand).trans_lt (hSpans θ hθ).2.2.2⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' (by linarith : b/12 ≤ 2*b) hCont hBetween
  have hRead := (hGraph t (hSigned (Ioo_subset_Icc_self ht))).2.1
  rw [← hE, ← he]
  change (E.q (0,B.tube.σ ((θ,b),t))).1 ∈ Ioo (b/12) (2*b)
  rwa [hRead]

/-- The two readings have uniform two-sided secants on the entire closed
radial interval of every diamond in the chosen positive prior. The constants
are chosen before the cells, pilot predictions and registered scale. -/
theorem SeedBox.station_secants (B : SeedBox e hχ b τ center) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    let P := B.prior hτ V I hI
    ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ θ : P.box, ∀ {r s : ℝ}, r ∈ Icc 0 (P.D θ.val).rim →
        s ∈ Icc 0 (P.D θ.val).rim → r ≤ s →
        a*(s-r) ≤ date (P.D θ.val) r - date (P.D θ.val) s ∧
        date (P.D θ.val) r - date (P.D θ.val) s ≤ A*(s-r) ∧
        s-r ≤ (P.D θ.val).affine s - (P.D θ.val).affine r ∧
        (P.D θ.val).affine s - (P.D θ.val).affine r ≤ K*(s-r) := by
  intro P
  let W := B.V ∩ {θ : Param | 0 < θ.1}
  have hW : IsOpen W := B.opened.inter (isOpen_lt continuous_const continuous_fst)
  have hBW : P.box ⊆ W := fun θ hθ => ⟨B.covers hθ,prior_positive_strength hθ⟩
  obtain ⟨hRim,d,hd,hArc,hQ,hDates⟩ := IncomingTube.smooth_arc B.opened B.spans B.tracks
  let J := Ioo (-d) (3*b/2)
  have h0 : (0 : ℝ) ∈ J :=
    ⟨neg_lt_zero.mpr hd,div_pos (mul_pos (by norm_num) B.spans.1) (by norm_num)⟩
  obtain ⟨k,hk,hEq⟩ := seed_density_smooth_extension (P := P) E hLift hRadius hW isOpen_Ioo
    (convex_Ioo _ _) h0 (fun _ hθ => hθ.2) (fun θ hθ => B.label θ hθ.1)
    (fun θ hθ => B.tracks θ hθ.1) hArc hQ hDates
  let f (p : Param × ℝ) := date (P.D p.1) p.2
  let g := -(seedFibreDerivative f)
  have hf : ContDiffOn ℝ ∞ f (W ×ˢ J) := hQ.fst
  have hg : ContinuousOn g (W ×ˢ J) := (seedFibreDerivative_smooth hW isOpen_Ioo hf).continuousOn.neg
  have hPairs : IsCompact (priorRadiusPairs P) :=
    priorRadiusPairs_compact (hRim.continuousOn.mono hBW) (fun _ _ => rfl)
  have hSub : priorRadiusPairs P ⊆ W ×ˢ J := fun p hp => ⟨hBW hp.1,hArc _ (hBW hp.1) hp.2⟩
  have hD (p : Param × ℝ) (hp : p ∈ priorRadiusPairs P) :
      HasDerivAt (date (P.D p.1)) (-g p) p.2 := by
    have hd := ((hf.contDiffAt ((hW.prod isOpen_Ioo).mem_nhds (hSub hp))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    change HasDerivAt (date (P.D p.1)) (-( -(seedFibreDerivative f p))) p.2
    rw [neg_neg]
    exact hd
  have hPos (p : Param × ℝ) (hp : p ∈ priorRadiusPairs P) : 0 < g p := by
    obtain ⟨R,hs,hR,_⟩ := (B.tracks p.1 (B.covers hp.1)).chart
    have hAgree : R.realize hχ hs = P.D p.1 := hR
    have hr : p.2 ∈ Icc 0 R.rim := by
      have h := hp.2
      rwa [← hAgree] at h
    obtain ⟨m,hm,hRay⟩ := (R.ray (0,p.2) ⟨R.zero_u,R.arc hr⟩).2
    have hRead : HasDerivAt (date (R.realize hχ hs)) (-m) p.2 := by
      change HasDerivAt (fun r => (R.q (0,r)).1) (-m) p.2
      simpa using hRay.hasFDerivAt.fst.hasDerivAt
    rw [hAgree] at hRead
    exact (neg_injective ((hD p hp).unique hRead)).symm ▸ hm
  have hNonempty : (priorRadiusPairs P).Nonempty :=
    ⟨(P.center,0),mem_closedBall_self P.positive.1.le,le_rfl,
      (P.D P.center).regular.2.2.2.2.2.1.le⟩
  obtain ⟨p,hp,hMin⟩ := hPairs.exists_isMinOn hNonempty (hg.mono hSub)
  obtain ⟨q,hq,hMax⟩ := hPairs.exists_isMaxOn hNonempty (hg.mono hSub)
  obtain ⟨K,hK⟩ := hPairs.exists_bound_of_continuousOn (hk.continuousOn.mono hSub)
  let K' := max K 1
  refine ⟨g p,hPos p hp,g q,hPos q hq,K',zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro θ r s hr hs hrs
  let D := P.D θ.val
  have hClock (t : ℝ) (ht : t ∈ Icc 0 D.rim) : D.k (0,t) ≤ K' := by
    have ht' : (θ.val,t) ∈ priorRadiusPairs P := ⟨θ.property,ht⟩
    have hBound : |k (θ.val,t)| ≤ K := by
      simpa only [Real.norm_eq_abs] using hK (θ.val,t) ht'
    rw [← hEq θ.val (hBW θ.property) t ht]
    exact (le_abs_self _).trans (hBound.trans (le_max_left _ _))
  have hD₀ (t : ℝ) (ht : t ∈ Icc r s) :
      HasDerivAt (date D) (-g (θ.val,t)) t :=
    hD (θ.val,t) ⟨θ.property,hr.1.trans ht.1,ht.2.trans hs.2⟩
  obtain ⟨R,hSeed,hR,_⟩ := (B.tracks θ.val (B.covers θ.property)).chart
  have hAgree : R.realize hχ hSeed = D := hR
  have hLower : s-r ≤ D.affine s - D.affine r := by
    have hDensity (t : ℝ) (ht : t ∈ Ioc 0 D.rim) : 1 ≤ D.k (0,t) := by
      rw [← hAgree] at ht ⊢
      exact (radial_clock_lower R hχ hSeed _ (Ioc_subset_Icc_self ht)).1
    simpa only [one_mul] using affine_secant_lower D hDensity hr hs hrs
  rcases hrs.eq_or_lt with rfl | hlt
  · simp
  have hCont : ContinuousOn (date D) (Icc r s) :=
    fun t ht => (hD₀ t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hSlope⟩ := exists_hasDerivAt_eq_slope (date D)
    (fun t => -g (θ.val,t)) hlt hCont (fun t ht => hD₀ t (Ioo_subset_Icc_self ht))
  have ht' : (θ.val,t) ∈ priorRadiusPairs P :=
    ⟨θ.property,hr.1.trans ht.1.le,ht.2.le.trans hs.2⟩
  have hSlopeEq := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hSlope
  have hUpper : D.affine s - D.affine r ≤ K'*(s-r) := by
    have hInterior : interior (Icc 0 D.rim : Set ℝ) ⊆ Ioc 0 D.rim := by
      rw [interior_Icc]
      exact Ioo_subset_Ioc_self
    exact (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le D.affineClock.1
      (fun t ht => (affine_hasDerivAt D (hInterior ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(affine_hasDerivAt D (hInterior ht)).deriv]
        exact hClock t (Ioc_subset_Icc_self (hInterior ht)))
      r hr s hs hlt.le
  refine ⟨?_,?_,hLower,hUpper⟩
  · linarith only [hSlopeEq,mul_le_mul_of_nonneg_right (hMin ht') (sub_nonneg.mpr hlt.le)]
  · linarith only [hSlopeEq,mul_le_mul_of_nonneg_right (hMax ht') (sub_nonneg.mpr hlt.le)]

end QG.Scalar.Measurements.Stations
